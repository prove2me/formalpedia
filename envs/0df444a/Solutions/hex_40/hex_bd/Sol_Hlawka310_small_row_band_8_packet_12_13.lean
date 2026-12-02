-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_12_13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:47:37.84983+00:00
-- url     : https://prove2.me/submissions/212595a2-bad3-4712-bb73-2981d1e49ef0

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

def smallRowParametersB8T12Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(5856697273129/8000000000000:ℚ),(4560065273129/8000000000000:ℚ),(10441/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (747574441/6424368000:ℚ) (89981791533,91938284391)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742), powerIntervalFromScaled (6508454567/25697472000:ℚ) (494147465853,500980356828)⟩,⟨powerIntervalFromScaled (237638756399860057/500000000000000000:ℚ) (3378764631696,3384033105386), powerIntervalFromScaled (713217254224997333/1000000000000000000:ℚ) (6107906924843,6112232288790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (89981791533,91938284391), powerIntervalFromScaled (2978362567/12848736000:ℚ) (407011404420,413005092502)⟩,⟨powerIntervalFromScaled (242037519616160057/500000000000000000:ℚ) (3470381549445,3475659353362), powerIntervalFromScaled (715819929656697333/1000000000000000000:ℚ) (6140447431478,6144748956600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435), powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364)⟩,⟨powerIntervalFromScaled (213142438823060057/500000000000000000:ℚ) (2882952635539,2888106040339), powerIntervalFromScaled (684473309733297333/1000000000000000000:ℚ) (5752173605320,5756743056584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (494147465853,500980356828), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884)⟩,⟨powerIntervalFromScaled (302230219021508537/500000000000000000:ℚ) (4798195277305,4803257438322), powerIntervalFromScaled (831140376947102759/1000000000000000000:ℚ) (7635329201947,7638287766544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (407011404420,413005092502), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (311624565531108537/500000000000000000:ℚ) (5017296798941,5022268098594), powerIntervalFromScaled (839853983090402759/1000000000000000000:ℚ) (7752376936482,7755211439065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (268698258793158537/500000000000000000:ℚ) (4041819251009,4047080195302), powerIntervalFromScaled (782509680273102759/1000000000000000000:ℚ) (6992488997255,6996081937182)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678)⟩,⟨powerIntervalFromScaled (92287663557536771/125000000000000000:ℚ) (6423775472601,6427859117726), powerIntervalFromScaled (198955657420989257/250000000000000000:ℚ) (7166699042779,7170128129752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1174649797530,1186193122647)⟩,⟨powerIntervalFromScaled (95027106532924271/125000000000000000:ℚ) (6703809485366,6707660156842), powerIntervalFromScaled (203626631555614257/250000000000000000:ℚ) (7413452636553,7416639277255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172)⟩,⟨powerIntervalFromScaled (83387423276361771/125000000000000000:ℚ) (5540436736760,5545136602543), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111)⟩,⟨powerIntervalFromScaled (373416106042649461/500000000000000000:ℚ) (6532335371224,6536330738076), powerIntervalFromScaled (401970978450515701/500000000000000000:ℚ) (7273606194642,7276931712762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1174649797530,1186193122647), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897)⟩,⟨powerIntervalFromScaled (386066417603349461/500000000000000000:ℚ) (6857638695766,6861354201332), powerIntervalFromScaled (412876251320765701/500000000000000000:ℚ) (7563235966953,7566269666731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172), powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518)⟩,⟨powerIntervalFromScaled (335831211022299461/500000000000000000:ℚ) (5595804621147,5600471487912), powerIntervalFromScaled (366491579076165701/500000000000000000:ℚ) (6356389591080,6360526711491)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976)⟩,⟨powerIntervalFromScaled (150161945902407449/200000000000000000:ℚ) (6583146380241,6587099536879), powerIntervalFromScaled (50471601862623651/62500000000000000:ℚ) (7321214967459,7324493636041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897), powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584)⟩,⟨powerIntervalFromScaled (155951330950247449/200000000000000000:ℚ) (6956632147737,6960258045126), powerIntervalFromScaled (52046468346392401/62500000000000000:ℚ) (7656821415134,7659757391311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040)⟩,⟨powerIntervalFromScaled (134369957321127449/200000000000000000:ℚ) (5598081801100,5602747293790), powerIntervalFromScaled (45786538801398651/62500000000000000:ℚ) (6351348761941,6355489841522)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2032867844007,2047710066134)⟩,⟨powerIntervalFromScaled (191165830332721751/250000000000000000:ℚ) (6761082715387,6764883647897), powerIntervalFromScaled (794330501654856399/1000000000000000000:ℚ) (7147106412980,7150554233727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1725122450205,1739020763859)⟩,⟨powerIntervalFromScaled (198883062889596751/250000000000000000:ℚ) (7162884863894,7166317603878), powerIntervalFromScaled (823179546338856399/1000000000000000000:ℚ) (7528884116825,7531953271739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2839201948100,2855571934693)⟩,⟨powerIntervalFromScaled (170969283618746751/250000000000000000:ℚ) (5744866703694,5749440844214), powerIntervalFromScaled (715542536712856399/1000000000000000000:ℚ) (6136976678833,6141280758402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2032867844007,2047710066134), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475)⟩,⟨powerIntervalFromScaled (381603772237395613/500000000000000000:ℚ) (6742314555954,6746131864644), powerIntervalFromScaled (24774510348256779/31250000000000000:ℚ) (7126821973077,7130289107902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1725122450205,1739020763859), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972)⟩,⟨powerIntervalFromScaled (398032421462545613/500000000000000000:ℚ) (7169881053980,7173307091168), powerIntervalFromScaled (25736214703888029/31250000000000000:ℚ) (7533945428664,7537009373809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2839201948100,2855571934693), powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748)⟩,⟨powerIntervalFromScaled (340321048773745613/500000000000000000:ℚ) (5705268098425,5709867419218), powerIntervalFromScaled (11127358136483077/15625000000000000:ℚ) (6094590573240,6098925620952)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2325987520113,2341529232127)⟩,⟨powerIntervalFromScaled (152124176804258207/200000000000000000:ℚ) (6709007329246,6712853515526), powerIntervalFromScaled (197527421503680681/250000000000000000:ℚ) (7091775747021,7095276056240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1977715809096,1992405576834)⟩,⟨powerIntervalFromScaled (159106649910118207/200000000000000000:ℚ) (7162897971642,7166330699077), powerIntervalFromScaled (205719203678130681/250000000000000000:ℚ) (7524845544861,7527918853305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3167826891271,3184498651226)⟩,⟨powerIntervalFromScaled (135264788422278207/200000000000000000:ℚ) (5652545959677,5657178193233), powerIntervalFromScaled (176919335722005681/250000000000000000:ℚ) (6038824349513,6043199496339)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2325987520113,2341529232127), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175)⟩,⟨powerIntervalFromScaled (756904805782919711/1000000000000000000:ℚ) (6661248008027,6665135187693), powerIntervalFromScaled (786308191456957037/1000000000000000000:ℚ) (7042057858892,7045604804008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1977715809096,1992405576834), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476)⟩,⟨powerIntervalFromScaled (793939265452819711/1000000000000000000:ℚ) (7141972014141,7145424731484), powerIntervalFromScaled (821135362558657037/1000000000000000000:ℚ) (7501627053183,7504724180660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3167826891271,3184498651226), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351)⟩,⟨powerIntervalFromScaled (670924885565319711/1000000000000000000:ℚ) (5586843626662,5591515887669), powerIntervalFromScaled (702124254341157037/1000000000000000000:ℚ) (5969825969811,5974249706919)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175), powerIntervalFromScaled (1492320573/2741063680:ℚ) (2640676328062,2656780911587)⟩,⟨powerIntervalFromScaled (752060998320733409/1000000000000000000:ℚ) (6599156360176,6603096100067), powerIntervalFromScaled (781381722841051489/1000000000000000000:ℚ) (6977790878026,6981397359561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493)⟩,⟨powerIntervalFromScaled (791284900330133409/1000000000000000000:ℚ) (7107168042843,7110653812400), powerIntervalFromScaled (818336740066351489/1000000000000000000:ℚ) (7464360791617,7467495933597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3516095907296,3532917490241)⟩,⟨powerIntervalFromScaled (664447340455333409/1000000000000000000:ℚ) (5508336470175,5513055104454), powerIntervalFromScaled (695494325435551489/1000000000000000000:ℚ) (5887774949154,5892254977902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1492320573/2741063680:ℚ) (2640676328062,2656780911587), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922)⟩,⟨powerIntervalFromScaled (746091381563076779/1000000000000000000:ℚ) (6522885278105,6526888433024), powerIntervalFromScaled (775332416000316351/1000000000000000000:ℚ) (6899130139187,6902808334859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511)⟩,⟨powerIntervalFromScaled (787572388504176779/1000000000000000000:ℚ) (7058579464790,7062110968158), powerIntervalFromScaled (814483426236216351/1000000000000000000:ℚ) (7413145942418,7416332891856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3516095907296,3532917490241), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286)⟩,⟨powerIntervalFromScaled (656893924926676779/1000000000000000000:ℚ) (5417232410711,5422002844607), powerIntervalFromScaled (687790458076916351/1000000000000000000:ℚ) (5792882848658,5797425931128)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3153671245685,3170333339866)⟩,⟨powerIntervalFromScaled (360666886926170491/500000000000000000:ℚ) (6209564749971,6213814821177), powerIntervalFromScaled (776974102063427123/1000000000000000000:ℚ) (6920449683252,6924108568620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602)⟩,⟨powerIntervalFromScaled (383766602039370491/500000000000000000:ℚ) (6798129814049,6801898201880), powerIntervalFromScaled (818389588238827123/1000000000000000000:ℚ) (7465063973391,7468198400537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4075720992760,4092458976795)⟩,⟨powerIntervalFromScaled (314560605079720491/500000000000000000:ℚ) (5086401329639,5091341093809), powerIntervalFromScaled (687827222477227123/1000000000000000000:ℚ) (5793334540281,5797877327867)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3153671245685,3170333339866), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837)⟩,⟨powerIntervalFromScaled (43917805121514127/62500000000000000:ℚ) (5976780572350,5981199463501), powerIntervalFromScaled (758162913769585881/1000000000000000000:ℚ) (6677405292539,6681278658691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054)⟩,⟨powerIntervalFromScaled (47117312670157877/62500000000000000:ℚ) (6622413870885,6626334021184), powerIntervalFromScaled (804314111038385881/1000000000000000000:ℚ) (7278518266043,7281838971058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4075720992760,4092458976795), powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941)⟩,⟨powerIntervalFromScaled (37979048158364127/62500000000000000:ℚ) (4835344134132,4840391882928), powerIntervalFromScaled (665957939062085881/1000000000000000000:ℚ) (5526613511973,5531321492778)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837), powerIntervalFromScaled (19109803291/25697472000:ℚ) (5227465016033,5242971257851)⟩,⟨powerIntervalFromScaled (548476867662431759/1000000000000000000:ℚ) (4163956337168,4169198028589), powerIntervalFromScaled (763490277948174121/1000000000000000000:ℚ) (6745958327221,6749772462391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385)⟩,⟨powerIntervalFromScaled (622427225509031759/1000000000000000000:ℚ) (5007648089188,5012623683719), powerIntervalFromScaled (814654985845874121/1000000000000000000:ℚ) (7415423802031,7418608458011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6270419173137,6283797201497)⟩,⟨powerIntervalFromScaled (444394273297831759/1000000000000000000:ℚ) (3063333991467,3068542418959), powerIntervalFromScaled (668434030229274121/1000000000000000000:ℚ) (5556613390760,5561303697082)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/25697472000:ℚ) (5227465016033,5242971257851), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (12010891549014927/31250000000000000:ℚ) (2478747032766,2483716591511), powerIntervalFromScaled (302471749198462769/500000000000000000:ℚ) (4803789782012,4808849798918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (339494097531562769/500000000000000000:ℚ) (5685056737297,5689668758394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6270419173137,6283797201497), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (250324041343262769/500000000000000000:ℚ) (3645049707376,3650335750145)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12589799644432,12603106920179)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286)⟩,⟨powerIntervalFromScaled (191630744857/5000000000000:ℚ) (85846448246,86434939231), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12589799644432,12603106920179), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (768343152331485881/1000000000000000000:ℚ) (6808596887236,6812356027536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (508113659957885881/1000000000000000000:ℚ) (3724607692253,3729893467916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (859600263119485881/1000000000000000000:ℚ) (8019685508910,8022227239252)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236)⟩,⟨powerIntervalFromScaled (205897208952658537/500000000000000000:ℚ) (2741122032910,2746220834300), powerIntervalFromScaled (982188539456002759/1000000000000000000:ℚ) (9741246291845,9741612998127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130)⟩,⟨powerIntervalFromScaled (76729793086858537/500000000000000000:ℚ) (649526366766,652081374648), powerIntervalFromScaled (669624516245402759/1000000000000000000:ℚ) (5571055275181,5575736990083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331)⟩,⟨powerIntervalFromScaled (251174335030158537/500000000000000000:ℚ) (3663124714798,3668410913842), powerIntervalFromScaled (1057758911265502759/1000000000000000000:ℚ) (10852309448553,10853585933501)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504)⟩,⟨powerIntervalFromScaled (721867178686774001/1000000000000000000:ℚ) (6216263998795,6220509023911), powerIntervalFromScaled (1045641065060397333/1000000000000000000:ℚ) (10671688675935,10672686332929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22273144858664,22355113016203)⟩,⟨powerIntervalFromScaled (411847821847574001/1000000000000000000:ℚ) (2741640599791,2746739619702), powerIntervalFromScaled (704949410430297333/1000000000000000000:ℚ) (6004898015054,6009297195775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845)⟩,⟨powerIntervalFromScaled (796793118394874001/1000000000000000000:ℚ) (7179451251846,7182868104315), powerIntervalFromScaled (1111620655594497333/1000000000000000000:ℚ) (11666520823615,11669106966637)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26776535554287,26897787721358)⟩,⟨powerIntervalFromScaled (222114800600029767/250000000000000000:ℚ) (8415437629999,8417522561629), powerIntervalFromScaled (266426429241130251/250000000000000000:ℚ) (10971274096264,10972736598820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22273144858664,22355113016203), powerIntervalFromScaled (25230546241/17131648000:ℚ) (23255087244012,23345288659601)⟩,⟨powerIntervalFromScaled (137669673863654767/250000000000000000:ℚ) (4188362596839,4193599819544), powerIntervalFromScaled (177613952697205251/250000000000000000:ℚ) (6073440896611,6077791238703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986)⟩,⟨powerIntervalFromScaled (238462633951529767/250000000000000000:ℚ) (9333996515367,9334920308269), powerIntervalFromScaled (281611685906830251/250000000000000000:ℚ) (11893860464622,11896827154780)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26776535554287,26897787721358), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597)⟩,⟨powerIntervalFromScaled (473824551955610057/500000000000000000:ℚ) (9245606937171,9246648312534), powerIntervalFromScaled (1131196027389342107/1000000000000000000:ℚ) (11966975112407,11970065526238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (23255087244012,23345288659601), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219)⟩,⟨powerIntervalFromScaled (297752136441860057/500000000000000000:ℚ) (4694842921852,4699942997198), powerIntervalFromScaled (761056642751542107/1000000000000000000:ℚ) (6714614758463,6718456099640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012)⟩,⟨powerIntervalFromScaled (503918565422310057/500000000000000000:ℚ) (10114361266522,10114526653850), powerIntervalFromScaled (1186400737730842107/1000000000000000000:ℚ) (12827057105406,12831650222868)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597), powerIntervalFromScaled (167798991413/102789888000:ℚ) (29106428459629,29249423294487)⟩,⟨powerIntervalFromScaled (503385077394917077/500000000000000000:ℚ) (10098767739999,10098910466120), powerIntervalFromScaled (1196668138610201391/1000000000000000000:ℚ) (12989073373903,12993959033603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25287963198788,25395810600194)⟩,⟨powerIntervalFromScaled (319968507461217077/500000000000000000:ℚ) (5214460182232,5219337958707), powerIntervalFromScaled (811306869180901391/1000000000000000000:ℚ) (7371009423444,7374238616544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823)⟩,⟨powerIntervalFromScaled (530731030220817077/500000000000000000:ℚ) (10907695451629,10909058307800), powerIntervalFromScaled (1246037097443801391/1000000000000000000:ℚ) (13776929026759,13783278120707)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (29106428459629,29249423294487), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430)⟩,⟨powerIntervalFromScaled (66613227715579433/62500000000000000:ℚ) (10972862572613,10974327571586), powerIntervalFromScaled (1262109819697935531/1000000000000000000:ℚ) (14036545117985,14043390852988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25287963198788,25395810600194), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347)⟩,⟨powerIntervalFromScaled (42747819835323183/62500000000000000:ℚ) (5745944864495,5750518313936), powerIntervalFromScaled (861193097289635531/1000000000000000000:ℚ) (8041371858874,8043889270765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113)⟩,⟨powerIntervalFromScaled (69669565373398183/62500000000000000:ℚ) (11713825191343,11716489996186), powerIntervalFromScaled (1305341943266235531/1000000000000000000:ℚ) (14742340437073,14750570956716)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430), powerIntervalFromScaled (345048994369/205579776000:ℚ) (30923085621310,31083636868357)⟩,⟨powerIntervalFromScaled (577927106686097933/500000000000000000:ℚ) (12348833046587,12352580003122), powerIntervalFromScaled (632510003442089859/500000000000000000:ℚ) (14083714376301,14090651091714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26873300869076,26995437914458)⟩,⟨powerIntervalFromScaled (379334073767247933/500000000000000000:ℚ) (6683897233462,6687765033588), powerIntervalFromScaled (428100055747139859/500000000000000000:ℚ) (7973454300544,7976047592166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780)⟩,⟨powerIntervalFromScaled (599334598045247933/500000000000000000:ℚ) (13020723562100,13025666711538), powerIntervalFromScaled (652535150113239859/500000000000000000:ℚ) (14737871886705,14746093483298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (345048994369/205579776000:ℚ) (30923085621310,31083636868357), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856)⟩,⟨powerIntervalFromScaled (29649505647006059/25000000000000000:ℚ) (12820435164825,12825016387935), powerIntervalFromScaled (324256025285803127/250000000000000000:ℚ) (14605704050826,14613662612662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26873300869076,26995437914458), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354)⟩,⟨powerIntervalFromScaled (19525043766421059/25000000000000000:ℚ) (6972841750007,6976452781260), powerIntervalFromScaled (220054303173253127/250000000000000000:ℚ) (8301801790056,8304020674801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181)⟩,⟨powerIntervalFromScaled (30641013969483559/25000000000000000:ℚ) (13449668576091,13455401686046), powerIntervalFromScaled (333454172468928127/250000000000000000:ℚ) (15213098453712,15222279828385)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856), powerIntervalFromScaled (351349668731/205579776000:ℚ) (32167326600191,32340189483969)⟩,⟨powerIntervalFromScaled (1216082443410290071/1000000000000000000:ℚ) (13297160704746,13302610659746), powerIntervalFromScaled (664506194009867129/500000000000000000:ℚ) (15133346586863,15142365380813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27959234316206,28091411062624)⟩,⟨powerIntervalFromScaled (803229624042190071/1000000000000000000:ℚ) (7264207004997,7267541719668), powerIntervalFromScaled (452067272942617129/500000000000000000:ℚ) (8632895562566,8634718045858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603)⟩,⟨powerIntervalFromScaled (1252513585673890071/1000000000000000000:ℚ) (13881358281306,13887906306605), powerIntervalFromScaled (681235600341567129/500000000000000000:ℚ) (15691483771595,15701652910193)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (32167326600191,32340189483969), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517)⟩,⟨powerIntervalFromScaled (1246159679121393181/1000000000000000000:ℚ) (13778903282146,13785256126380), powerIntervalFromScaled (1360983563112062883/1000000000000000000:ℚ) (15666533683158,15676650780039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27959234316206,28091411062624), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586)⟩,⟨powerIntervalFromScaled (825350450722893181/1000000000000000000:ℚ) (7557864882127,7560904140281), powerIntervalFromScaled (927950667118962883/1000000000000000000:ℚ) (8966605198515,8968009718082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603), powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972)⟩,⟨powerIntervalFromScaled (1279286906554293181/1000000000000000000:ℚ) (14315673010677,14323060427007), powerIntervalFromScaled (1391032333057562883/1000000000000000000:ℚ) (16172904140071,16184088527680)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33438177692379,33623845689476)⟩,⟨powerIntervalFromScaled (1276210771783128271/1000000000000000000:ℚ) (14265559232087,14272848814587), powerIntervalFromScaled (348234087577582311/250000000000000000:ℚ) (16205159649126,16216412804235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586), powerIntervalFromScaled (167698627981/102789888000:ℚ) (29068490122612,29211123803504)⟩,⟨powerIntervalFromScaled (847362940274028271/1000000000000000000:ℚ) (7853690966246,7856416035275), powerIntervalFromScaled (237916040428282311/250000000000000000:ℚ) (9302803746163,9303769171670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856)⟩,⟨powerIntervalFromScaled (1305959178587828271/1000000000000000000:ℚ) (14752495587495,14760746392763), powerIntervalFromScaled (354874654387082311/250000000000000000:ℚ) (16657238287455,16669464909387)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33438177692379,33623845689476), powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323)⟩,⟨powerIntervalFromScaled (1306234584821056541/1000000000000000000:ℚ) (14757027454263,14765287315504), powerIntervalFromScaled (712434750365720263/500000000000000000:ℚ) (16749121261680,16761547914255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (29068490122612,29211123803504), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783)⟩,⟨powerIntervalFromScaled (869265827844356541/1000000000000000000:ℚ) (8151564308821,8153956862779), powerIntervalFromScaled (487636821588720263/500000000000000000:ℚ) (9641367513596,9641873146077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454)⟩,⟨powerIntervalFromScaled (1332529085338656541/1000000000000000000:ℚ) (15191711208486,15200848924259), powerIntervalFromScaled (723934306872270263/500000000000000000:ℚ) (17144367260281,17157662603154)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34735724171578,34934697173346)⟩,⟨powerIntervalFromScaled (1336230005411498077/1000000000000000000:ℚ) (15253209271077,15262472642825), powerIntervalFromScaled (1456781791712353797/1000000000000000000:ℚ) (17298317633502,17311954906272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30201143335694,30354656778129)⟩,⟨powerIntervalFromScaled (891057873236498077/1000000000000000000:ℚ) (8451367215837,8453409334587), powerIntervalFromScaled (998777752190653797/1000000000000000000:ℚ) (9982175879754,9982201450891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550)⟩,⟨powerIntervalFromScaled (1358995335828898077/1000000000000000000:ℚ) (15633207335562,15643255008581), powerIntervalFromScaled (1476140909232753797/1000000000000000000:ℚ) (17634174320888,17648564373784)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34735724171578,34934697173346), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920)⟩,⟨powerIntervalFromScaled (136619594362362663/100000000000000000:ℚ) (15754008297135,15764308102380), powerIntervalFromScaled (744336012927208497/500000000000000000:ℚ) (17852650091537,17867534790358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30201143335694,30354656778129), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688)⟩,⟨powerIntervalFromScaled (91273786003522663/100000000000000000:ℚ) (8752985055479,8754659223667), powerIntervalFromScaled (511087577815608497/500000000000000000:ℚ) (10324636793507,10325111122274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454)⟩,⟨powerIntervalFromScaled (138535666364702663/100000000000000000:ℚ) (16076873595396,16087853799155), powerIntervalFromScaled (752157059303908497/500000000000000000:ℚ) (18126544852229,18142055107924)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920), powerIntervalFromScaled (737353046453/411159552000:ℚ) (35726453485237,35935737110114)⟩,⟨powerIntervalFromScaled (353547947378774851/250000000000000000:ℚ) (16566606925135,16578636956734), powerIntervalFromScaled (743414654326398209/500000000000000000:ℚ) (17820470083857,17835281681543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688), powerIntervalFromScaled (345779751757/205579776000:ℚ) (31066032328790,31227986400007)⟩,⟨powerIntervalFromScaled (238091263172374851/250000000000000000:ℚ) (9312799707885,9313751808211), powerIntervalFromScaled (508027118821048209/500000000000000000:ℚ) (10234704060637,10235045496064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197)⟩,⟨powerIntervalFromScaled (357418071002949851/250000000000000000:ℚ) (16831419469742,16844025903591), powerIntervalFromScaled (750291972380548209/500000000000000000:ℚ) (18061110457135,18076470719456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (737353046453/411159552000:ℚ) (35726453485237,35935737110114), powerIntervalFromScaled (370251691817/205579776000:ℚ) (36060050088298,36272834324760)⟩,⟨powerIntervalFromScaled (714661615373406227/500000000000000000:ℚ) (16825433999053,16838027337991), powerIntervalFromScaled (187822830796241503/125000000000000000:ℚ) (18096162287369,18111602855575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (31066032328790,31227986400007), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31357267921967,31522089480145)⟩,⟨powerIntervalFromScaled (481640557551056227/500000000000000000:ℚ) (9468917114356,9469659115133), powerIntervalFromScaled (128438520238554003/125000000000000000:ℚ) (10403193749546,10403785085151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197), powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914)⟩,⟨powerIntervalFromScaled (721467601304656227/500000000000000000:ℚ) (17059341995762,17072449347020), powerIntervalFromScaled (189303812348166503/125000000000000000:ℚ) (18304378398973,18320298013739)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (36060050088298,36272834324760), powerIntervalFromScaled (49576914721/27410636800:ℚ) (36395325590910,36611642470231)⟩,⟨powerIntervalFromScaled (1444446901705786627/1000000000000000000:ℚ) (17085381410318,17098546270216), powerIntervalFromScaled (1518329609269048127/1000000000000000000:ℚ) (18373065128680,18389143522961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31357267921967,31522089480145), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31649975038395,31817691197386)⟩,⟨powerIntervalFromScaled (974168685072686627/1000000000000000000:ℚ) (9625437516501,9625965169991), powerIntervalFromScaled (1038934481984548127/1000000000000000000:ℚ) (10572134100005,10572979949998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727)⟩,⟨powerIntervalFromScaled (1456171382313986627/1000000000000000000:ℚ) (17287760753357,17301374515617), powerIntervalFromScaled (1528251327918648127/1000000000000000000:ℚ) (18548209311212,18564694248974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (36395325590910,36611642470231), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133)⟩,⟨powerIntervalFromScaled (364890668266529879/250000000000000000:ℚ) (17346437848788,17360182404355), powerIntervalFromScaled (1534070057667463867/1000000000000000000:ℚ) (18651167065409,18667892101944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31649975038395,31817691197386), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809)⟩,⟨powerIntervalFromScaled (246256904453654879/250000000000000000:ℚ) (9782347571884,9782656681083), powerIntervalFromScaled (1050333041535063867/1000000000000000000:ℚ) (10741511473189,10742616399077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020)⟩,⟨powerIntervalFromScaled (367345168098279879/250000000000000000:ℚ) (17516662627352,17530788235135), powerIntervalFromScaled (1542046269556163867/1000000000000000000:ℚ) (18792589665993,18809645836311)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133), powerIntervalFromScaled (749954395177/411159552000:ℚ) (37070918424055,37294397071345)⟩,⟨powerIntervalFromScaled (1474670416769063511/1000000000000000000:ℚ) (17608592121411,17622924508459), powerIntervalFromScaled (1549803853248271391/1000000000000000000:ℚ) (18930456670396,18947837125978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32239808354455,32413395395315)⟩,⟨powerIntervalFromScaled (995857769860763511/1000000000000000000:ℚ) (9939634091272,9939720509816), powerIntervalFromScaled (1061703685645271391/1000000000000000000:ℚ) (10911312379919,10912680890589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469)⟩,⟨powerIntervalFromScaled (1482562923477663511/1000000000000000000:ℚ) (17746034617536,17760677446400), powerIntervalFromScaled (1555815162560671391/1000000000000000000:ℚ) (19037506049378,19055139300914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (37070918424055,37294397071345), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052)⟩,⟨powerIntervalFromScaled (744885003000200849/500000000000000000:ℚ) (17871833149394,17886761464845), powerIntervalFromScaled (1565530859035669141/1000000000000000000:ℚ) (19210922628943,19228967240979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32239808354455,32413395395315), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663)⟩,⟨powerIntervalFromScaled (503329499520200849/500000000000000000:ℚ) (10097143666787,10097284034725), powerIntervalFromScaled (1073046260796769141/1000000000000000000:ℚ) (11081523476931,11083160028734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069)⟩,⟨powerIntervalFromScaled (747858993769600849/500000000000000000:ℚ) (17975863836394,17991029203052), powerIntervalFromScaled (1569557847237369141/1000000000000000000:ℚ) (19282945159130,19301161279740)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37753242198905,37984011901778)⟩,⟨powerIntervalFromScaled (300972263033957951/200000000000000000:ℚ) (18136149965488,18151682267392), powerIntervalFromScaled (1581250939372888829/1000000000000000000:ℚ) (19492553736199,19511271202702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32835541264734,33015108656501)⟩,⟨powerIntervalFromScaled (203486232891637951/200000000000000000:ℚ) (10254913308061,10255284507855), powerIntervalFromScaled (1084360614845188829/1000000000000000000:ℚ) (11252131563326,11254040560165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069), powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154)⟩,⟨powerIntervalFromScaled (301769143573677951/200000000000000000:ℚ) (18206137506939,18221830669368), powerIntervalFromScaled (1583274165310488829/1000000000000000000:ℚ) (19528893802592,19547698519423)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37753242198905,37984011901778), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (759972109945137231/500000000000000000:ℚ) (18401531711375,18417676018922), powerIntervalFromScaled (1596963959900207491/1000000000000000000:ℚ) (19775338894624,19794737874212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32835541264734,33015108656501), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (514087063236587231/500000000000000000:ℚ) (10413016731566,10413622758258), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (760972984526537231/500000000000000000:ℚ) (18436842960588,18453069118145), powerIntervalFromScaled (1596963959900207491/1000000000000000000:ℚ) (19775338894624,19794737874212)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T12Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T12Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655)⟩,⟨powerIntervalFromScaled (179455661708510057/500000000000000000:ℚ) (2243121665591,2247941216763), powerIntervalFromScaled (635976461257797333/1000000000000000000:ℚ) (5167451178461,5172352240228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807), powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315)⟩,⟨powerIntervalFromScaled (188067736675510057/500000000000000000:ℚ) (2401862259462,2406786564629), powerIntervalFromScaled (644172470841397333/1000000000000000000:ℚ) (5264879956737,5269732082558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435), powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364)⟩,⟨powerIntervalFromScaled (213142438823060057/500000000000000000:ℚ) (2882952635539,2888106040339), powerIntervalFromScaled (684473309733297333/1000000000000000000:ℚ) (5752173605320,5756743056584)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605)⟩,⟨powerIntervalFromScaled (254231362235458537/500000000000000000:ℚ) (3728340747408,3733626450193), powerIntervalFromScaled (64273064823183311/100000000000000000:ℚ) (5247699066121,5252560010753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1899892653606,1914355269366)⟩,⟨powerIntervalFromScaled (265742306297408537/500000000000000000:ℚ) (3977122757896,3982391763620), powerIntervalFromScaled (65988785890133311/100000000000000000:ℚ) (5453285994987,5458036190525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462)⟩,⟨powerIntervalFromScaled (292125987042608537/500000000000000000:ℚ) (4566001551692,4571144309803), powerIntervalFromScaled (70978593399403311/100000000000000000:ℚ) (6065089303002,6069445655462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627)⟩,⟨powerIntervalFromScaled (536896176029795661/1000000000000000000:ℚ) (4036331094651,4041592780840), powerIntervalFromScaled (667606996733502759/1000000000000000000:ℚ) (5546587520809,5551283759812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1899892653606,1914355269366), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (566618410411195661/1000000000000000000:ℚ) (4366377387190,4371575914224), powerIntervalFromScaled (690565858171802759/1000000000000000000:ℚ) (5827012848970,5831533507766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (620462098947395661/1000000000000000000:ℚ) (4984602299489,4989588044192), powerIntervalFromScaled (743137990477002759/1000000000000000000:ℚ) (6485254383599,6489288355984)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718)⟩,⟨powerIntervalFromScaled (72487655957036771/125000000000000000:ℚ) (4516487908796,4521645689620), powerIntervalFromScaled (161413691528389257/250000000000000000:ℚ) (5282561522271,5287404488275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404)⟩,⟨powerIntervalFromScaled (76664758710961771/125000000000000000:ℚ) (4901103873356,4906125107641), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172)⟩,⟨powerIntervalFromScaled (83387423276361771/125000000000000000:ℚ) (5540436736760,5545136602543), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3128320790575,3144964848522)⟩,⟨powerIntervalFromScaled (298500234372099461/500000000000000000:ℚ) (4712059440607,4717153424933), powerIntervalFromScaled (631198148145619179/1000000000000000000:ℚ) (5110914471276,5115842724276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404), powerIntervalFromScaled (9540977249/17131648000:ℚ) (2775161372604,2791452902181)⟩,⟨powerIntervalFromScaled (316175831689149461/500000000000000000:ℚ) (5124544877360,5129466656580), powerIntervalFromScaled (664573927356519179/1000000000000000000:ℚ) (5509867340005,5514585085293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2240133042624,2255488402365)⟩,⟨powerIntervalFromScaled (342974056679949461/500000000000000000:ℚ) (5770261781379,5774819567167), powerIntervalFromScaled (718247480191719179/1000000000000000000:ℚ) (6170847362793,6175126393671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3128320790575,3144964848522), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216)⟩,⟨powerIntervalFromScaled (596412266030999567/1000000000000000000:ℚ) (4705288709470,4710385099999), powerIntervalFromScaled (315192701668515701/500000000000000000:ℚ) (5101317605506,5106250385260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9540977249/17131648000:ℚ) (2775161372604,2791452902181), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444)⟩,⟨powerIntervalFromScaled (633756241608199567/1000000000000000000:ℚ) (5141157350842,5146071169605), powerIntervalFromScaled (332850672567065701/500000000000000000:ℚ) (5523507587351,5528217384689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2240133042624,2255488402365), powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518)⟩,⟨powerIntervalFromScaled (687064108400799567/1000000000000000000:ℚ) (5783961104874,5788510001495), powerIntervalFromScaled (359602089066065701/500000000000000000:ℚ) (6182840941356,6187111038488)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3452257016383,3469063416880)⟩,⟨powerIntervalFromScaled (118955965024327449/200000000000000000:ℚ) (4686513925623,4691616915173), powerIntervalFromScaled (628527826407974511/1000000000000000000:ℚ) (5079404704655,5084347723315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3058519645107,3075109167072)⟩,⟨powerIntervalFromScaled (126835050020487449/200000000000000000:ℚ) (5146116394637,5151027822155), powerIntervalFromScaled (665842994977174511/1000000000000000000:ℚ) (5525222110835,5529930905726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2530035241681,2545962602844)⟩,⟨powerIntervalFromScaled (137417981305047449/200000000000000000:ℚ) (5784277908834,5788826599337), powerIntervalFromScaled (719071112378874511/1000000000000000000:ℚ) (6181172333189,6185443675230)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3452257016383,3469063416880), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313)⟩,⟨powerIntervalFromScaled (592105288259745551/1000000000000000000:ℚ) (4655805016278,4660918566579), powerIntervalFromScaled (39101735673767401/62500000000000000:ℚ) (5045253578031,5050212283242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3058519645107,3075109167072), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819)⟩,⟨powerIntervalFromScaled (633611086109145551/1000000000000000000:ℚ) (5139439759073,5144354404456), powerIntervalFromScaled (41562594244242401/62500000000000000:ℚ) (5515039244399,5519753981801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2530035241681,2545962602844), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040)⟩,⟨powerIntervalFromScaled (686027021687045551/1000000000000000000:ℚ) (5771230079684,5775787238697), powerIntervalFromScaled (44865621765654901/62500000000000000:ℚ) (6165865884881,6170148616523)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3793606582533,3810433843787)⟩,⟨powerIntervalFromScaled (147097735891396751/250000000000000000:ℚ) (4613262550620,4618390250413), powerIntervalFromScaled (621687752354856399/1000000000000000000:ℚ) (4998972082514,5003951516167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897)⟩,⟨powerIntervalFromScaled (158016571963646751/250000000000000000:ℚ) (5121171701181,5126095087347), powerIntervalFromScaled (663179672036156399/1000000000000000000:ℚ) (5493013391035,5497740889902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2839201948100,2855571934693)⟩,⟨powerIntervalFromScaled (170969283618746751/250000000000000000:ℚ) (5744866703694,5749440844214), powerIntervalFromScaled (715542536712856399/1000000000000000000:ℚ) (6136976678833,6141280758402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3793606582533,3810433843787), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031)⟩,⟨powerIntervalFromScaled (291819615859595613/500000000000000000:ℚ) (4559017942895,4564162866753), powerIntervalFromScaled (19272201790363029/31250000000000000:ℚ) (4940698322062,4945702979833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930)⟩,⟨powerIntervalFromScaled (314771770714645613/500000000000000000:ℚ) (5091382908571,5096320347133), powerIntervalFromScaled (10318444383845577/15625000000000000:ℚ) (5459224967882,5463971796753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2839201948100,2855571934693), powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748)⟩,⟨powerIntervalFromScaled (340321048773745613/500000000000000000:ℚ) (5705268098425,5709867419218), powerIntervalFromScaled (11127358136483077/15625000000000000:ℚ) (6094590573240,6098925620952)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031), powerIntervalFromScaled (137623675727/205579776000:ℚ) (4152512555916,4169210536507)⟩,⟨powerIntervalFromScaled (115570550716658207/200000000000000000:ℚ) (4493233788620,4498398356480), powerIntervalFromScaled (152674687727455681/250000000000000000:ℚ) (4870600969236,4875634660892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332)⟩,⟨powerIntervalFromScaled (125209137720158207/200000000000000000:ℚ) (5050170519324,5055126986441), powerIntervalFromScaled (164151735227405681/250000000000000000:ℚ) (5413780440521,5418552794122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3167826891271,3184498651226)⟩,⟨powerIntervalFromScaled (135264788422278207/200000000000000000:ℚ) (5652545959677,5657178193233), powerIntervalFromScaled (176919335722005681/250000000000000000:ℚ) (6038824349513,6043199496339)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (137623675727/205579776000:ℚ) (4152512555916,4169210536507), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041)⟩,⟨powerIntervalFromScaled (571034278896319711/1000000000000000000:ℚ) (4416104340801,4421290178160), powerIntervalFromScaled (603655687876657037/1000000000000000000:ℚ) (4788879715055,4793945425508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141)⟩,⟨powerIntervalFromScaled (621575735686319711/1000000000000000000:ℚ) (4997658238733,5002638251876), powerIntervalFromScaled (651862485074157037/1000000000000000000:ℚ) (5356812447535,5361616024377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3167826891271,3184498651226), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351)⟩,⟨powerIntervalFromScaled (670924885565319711/1000000000000000000:ℚ) (5586843626662,5591515887669), powerIntervalFromScaled (702124254341157037/1000000000000000000:ℚ) (5969825969811,5974249706919)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992)⟩,⟨powerIntervalFromScaled (543709571780233409/1000000000000000000:ℚ) (4111267020339,4116517657147), powerIntervalFromScaled (605540790809816351/1000000000000000000:ℚ) (4810710085256,4815767436998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141), powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902)⟩,⟨powerIntervalFromScaled (599128687189233409/1000000000000000000:ℚ) (4736582668562,4741667821007), powerIntervalFromScaled (656106848452916351/1000000000000000000:ℚ) (5407766761870,5412542452244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286)⟩,⟨powerIntervalFromScaled (646290172550833409/1000000000000000000:ℚ) (5290146676897,5294985687411), powerIntervalFromScaled (705450592367516351/1000000000000000000:ℚ) (6011126530172,6015521319091)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803)⟩,⟨powerIntervalFromScaled (240991534579320491/500000000000000000:ℚ) (3448526106512,3453802003624), powerIntervalFromScaled (601120938506085881/1000000000000000000:ℚ) (4759575404686,4764652110889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (273943112970870491/500000000000000000:ℚ) (4157416976396,4162659830319), powerIntervalFromScaled (656588466109885881/1000000000000000000:ℚ) (5413558241198,5418330718260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286), powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941)⟩,⟨powerIntervalFromScaled (294667105572420491/500000000000000000:ℚ) (4624054684816,4629178848283), powerIntervalFromScaled (703764735493185881/1000000000000000000:ℚ) (5990183361733,5994592881100)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (286400154412912769/500000000000000000:ℚ) (4436041056255,4441221579773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (319404634979762769/500000000000000000:ℚ) (5201061008528,5205945484323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (340151631647062769/500000000000000000:ℚ) (5701125569110,5705727501345)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3557471405557/10000000000000:ℚ) (2214333272810,2219132129405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557), powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964)⟩,⟨powerIntervalFromScaled (44032413747438207/200000000000000000:ℚ) (1099634178873,1103125480638), powerIntervalFromScaled (611288145234485881/1000000000000000000:ℚ) (4877459454372,4882490368860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15616164242106,15648125617994)⟩,⟨powerIntervalFromScaled (6797698783258207/200000000000000000:ℚ) (72049499276,72561662917), powerIntervalFromScaled (382962600137485881/1000000000000000000:ℚ) (2465719590323,2470681725309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16832339687952,16872593634913)⟩,⟨powerIntervalFromScaled (21366858206618207/200000000000000000:ℚ) (382970312491,384768547429), powerIntervalFromScaled (505409401829385881/1000000000000000000:ℚ) (3695727008721,3701013166240)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388)⟩,⟨powerIntervalFromScaled (51477400931224271/125000000000000000:ℚ) (2741362742328,2746461645170), powerIntervalFromScaled (13682352352870577/15625000000000000:ℚ) (8239323302808,8241614888198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15616164242106,15648125617994), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (23134073592336771/125000000000000000:ℚ) (853611965502,856633616818), powerIntervalFromScaled (18809069397569279/31250000000000000:ℚ) (4768463119300,4773536517887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16832339687952,16872593634913), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (38336266665411771/125000000000000000:ℚ) (1783368120590,1787788557509), powerIntervalFromScaled (6110479221299351/7812500000000000:ℚ) (6987688186063,6991285553931)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298)⟩,⟨powerIntervalFromScaled (678203926070395661/1000000000000000000:ℚ) (5675480538396,5680098540953), powerIntervalFromScaled (943282399462202759/1000000000000000000:ℚ) (9183526798470,9184650033760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405)⟩,⟨powerIntervalFromScaled (406532782375195661/1000000000000000000:ℚ) (2690181704352,2695258348728), powerIntervalFromScaled (645088483472902759/1000000000000000000:ℚ) (5275804416905,5280650893425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391)⟩,⟨powerIntervalFromScaled (585414251421395661/1000000000000000000:ℚ) (4579257606831,4584396211838), powerIntervalFromScaled (857538016571502759/1000000000000000000:ℚ) (7991635508547,7994208568566)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298), powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202)⟩,⟨powerIntervalFromScaled (819587478826256299/1000000000000000000:ℚ) (7481008328316,7484126521408), powerIntervalFromScaled (96520024597353311/100000000000000000:ℚ) (9496448040382,9497152606023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20948052214729,21019229096055)⟩,⟨powerIntervalFromScaled (523801701743356299/1000000000000000000:ℚ) (3893537701945,3898814881846), powerIntervalFromScaled (65437428685883311/100000000000000000:ℚ) (5386948740432,5391735907789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391), powerIntervalFromScaled (296642737/201548800:ℚ) (23223123731057,23313054078478)⟩,⟨powerIntervalFromScaled (734554397120856299/1000000000000000000:ℚ) (6376275377407,6380396823213), powerIntervalFromScaled (88375678510113311/100000000000000000:ℚ) (8350543864422,8352705563816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674)⟩,⟨powerIntervalFromScaled (435302491947508537/500000000000000000:ℚ) (8169889290531,8172260872667), powerIntervalFromScaled (102169617872805211/100000000000000000:ℚ) (10317590444777,10318054320314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20948052214729,21019229096055), powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128)⟩,⟨powerIntervalFromScaled (281172680502158537/500000000000000000:ℚ) (4318427645772,4323637639124), powerIntervalFromScaled (69795331017345211/100000000000000000:ℚ) (5918165311588,5922624680934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (23223123731057,23313054078478), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331)⟩,⟨powerIntervalFromScaled (394926256318558537/500000000000000000:ℚ) (7088408834610,7091912317852), powerIntervalFromScaled (94482816189375211/100000000000000000:ℚ) (9205487403019,9206581749262)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786)⟩,⟨powerIntervalFromScaled (921046015233259881/1000000000000000000:ℚ) (8869448493827,8870976567909), powerIntervalFromScaled (1077661232488597333/1000000000000000000:ℚ) (11151013513023,11152760580502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741)⟩,⟨powerIntervalFromScaled (600033592587159881/1000000000000000000:ℚ) (4747021915987,4752103253448), powerIntervalFromScaled (740715582784097333/1000000000000000000:ℚ) (6454440218312,6458499192451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25254515894431,25362066670779)⟩,⟨powerIntervalFromScaled (844844399156059881/1000000000000000000:ℚ) (7819663650127,7822425683784), powerIntervalFromScaled (1005644775887897333/1000000000000000000:ℚ) (10082328848972,10082447722910)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26465447599560,26583865993989)⟩,⟨powerIntervalFromScaled (995249446979873317/1000000000000000000:ℚ) (9930778511456,9930877563320), powerIntervalFromScaled (1082393715962860869/1000000000000000000:ℚ) (11222414238025,11224275509531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741), powerIntervalFromScaled (25132623737/17131648000:ℚ) (23058780624267,23147320471118)⟩,⟨powerIntervalFromScaled (661204337866773317/1000000000000000000:ℚ) (5469163099024,5473904273466), powerIntervalFromScaled (738739163675760869/1000000000000000000:ℚ) (6429333451987,6433412641055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25254515894431,25362066670779), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25776793772861,25888999556684)⟩,⟨powerIntervalFromScaled (923870416645473317/1000000000000000000:ℚ) (8909150962371,8910628730156), powerIntervalFromScaled (1012907072232360869/1000000000000000000:ℚ) (10188559859600,10188833549010)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26465447599560,26583865993989), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562)⟩,⟨powerIntervalFromScaled (1020608301146974001/1000000000000000000:ℚ) (10301592009793,10302032177455), powerIntervalFromScaled (554684717432623523/500000000000000000:ℚ) (11632121613050,11634650727503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (23058780624267,23147320471118), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312)⟩,⟨powerIntervalFromScaled (679941603617674001/1000000000000000000:ℚ) (5696705024208,5701309738383), powerIntervalFromScaled (379467070870123523/500000000000000000:ℚ) (6687315891299,6691180756718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25776793772861,25888999556684), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845)⟩,⟨powerIntervalFromScaled (951742918477074001/1000000000000000000:ℚ) (9303926790435,9304890719627), powerIntervalFromScaled (521241108046773523/500000000000000000:ℚ) (10624761314338,10625687246167)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721)⟩,⟨powerIntervalFromScaled (1045815815179184909/1000000000000000000:ℚ) (10674286628004,10675288264478), powerIntervalFromScaled (284050104800205251/250000000000000000:ℚ) (12044168921800,12047390660233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732)⟩,⟨powerIntervalFromScaled (698457214058384909/1000000000000000000:ℚ) (5924399084155,5928854188060), powerIntervalFromScaled (194728106350480251/250000000000000000:ℚ) (6945648081509,6949284021805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26838734068275,26960554829250)⟩,⟨powerIntervalFromScaled (979532556063184909/1000000000000000000:ℚ) (9702844979100,9703265274200), powerIntervalFromScaled (267995606938430251/250000000000000000:ℚ) (11065524112247,11067135307697)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611)⟩,⟨powerIntervalFromScaled (267717524710779767/250000000000000000:ℚ) (11048803152612,11050387883707), powerIntervalFromScaled (290721150695861213/250000000000000000:ℚ) (12458392743914,12462331234187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402)⟩,⟨powerIntervalFromScaled (179187291551154767/250000000000000000:ℚ) (6152078574555,6156371518731), powerIntervalFromScaled (199667956940636213/250000000000000000:ℚ) (7204157716329,7207550772944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26838734068275,26960554829250), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986)⟩,⟨powerIntervalFromScaled (251809404103929767/250000000000000000:ℚ) (10105598619394,10105751268188), powerIntervalFromScaled (275351457355236213/250000000000000000:ℚ) (11510691681314,11513020658202)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215)⟩,⟨powerIntervalFromScaled (547884652404536927/500000000000000000:ℚ) (11424987140936,11427175971443), powerIntervalFromScaled (1189419966751142107/1000000000000000000:ℚ) (12874633375345,12879312094101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730)⟩,⟨powerIntervalFromScaled (367407750395686927/500000000000000000:ℚ) (6379581828541,6383700659463), powerIntervalFromScaled (818210210102642107/1000000000000000000:ℚ) (7462677306888,7465814159864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27923918088493,28055765214531)⟩,⟨powerIntervalFromScaled (517428213837636927/500000000000000000:ℚ) (10511741403357,10512495819943), powerIntervalFromScaled (1130750588782742107/1000000000000000000:ℚ) (11960111671627,11963190443805)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28765895240030,28905656601907)⟩,⟨powerIntervalFromScaled (283526294208687467/250000000000000000:ℚ) (12011830428572,12014997064712), powerIntervalFromScaled (1189353906802806491/1000000000000000000:ℚ) (12873591828191,12878268670234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730), powerIntervalFromScaled (10442840657/6852659200:ℚ) (25052539077895,25158303003512)⟩,⟨powerIntervalFromScaled (191561962610887467/250000000000000000:ℚ) (6781529410545,6785312417204), powerIntervalFromScaled (814618546963306491/1000000000000000000:ℚ) (7414939971268,7418125114476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27923918088493,28055765214531), powerIntervalFromScaled (66151330351/41115955200:ℚ) (28198854880141,28333273542119)⟩,⟨powerIntervalFromScaled (268995226832662467/250000000000000000:ℚ) (11125696217871,11127402948762), powerIntervalFromScaled (1132115600824006491/1000000000000000000:ℚ) (11981148056904,11984262528587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28765895240030,28905656601907), powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239)⟩,⟨powerIntervalFromScaled (573292536242760057/500000000000000000:ℚ) (12204849828783,12208347203132), powerIntervalFromScaled (1202358066495728603/1000000000000000000:ℚ) (13079132674540,13084182209708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (25052539077895,25158303003512), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262)⟩,⟨powerIntervalFromScaled (387624728136010057/500000000000000000:ℚ) (6898053342566,6901732511047), powerIntervalFromScaled (824079008798028603/1000000000000000000:ℚ) (7540887357506,7543944149171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (28198854880141,28333273542119), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012)⟩,⟨powerIntervalFromScaled (544940518248310057/500000000000000000:ℚ) (11335669532934,11337713294370), powerIntervalFromScaled (1146568445973028603/1000000000000000000:ℚ) (12204592034993,12208088964666)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29291221708082,29435978950868)⟩,⟨powerIntervalFromScaled (1159025401459589831/1000000000000000000:ℚ) (12398214429247,12402047542397), powerIntervalFromScaled (1215323704248301391/1000000000000000000:ℚ) (13285077751583,13290505380027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25507768490800,25617570301157)⟩,⟨powerIntervalFromScaled (784193791357489831/1000000000000000000:ℚ) (7014452301356,7018024923578), powerIntervalFromScaled (833482839277201391/1000000000000000000:ℚ) (7666739866814,7669665389454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012), powerIntervalFromScaled (889928211/548212736:ℚ) (28753105679815,28892745963026)⟩,⟨powerIntervalFromScaled (1103758913948789831/1000000000000000000:ℚ) (11546530183426,11548918037325), powerIntervalFromScaled (1161000405464101391/1000000000000000000:ℚ) (12429000170396,12432887139443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29291221708082,29435978950868), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977)⟩,⟨powerIntervalFromScaled (1171425946148075209/1000000000000000000:ℚ) (12591906143542,12596079918788), powerIntervalFromScaled (30706264640472987/25000000000000000:ℚ) (13491408438957,13497219480996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25507768490800,25617570301157), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414)⟩,⟨powerIntervalFromScaled (793080624419875209/1000000000000000000:ℚ) (7130707684083,7134171125487), powerIntervalFromScaled (21070744731565487/25000000000000000:ℚ) (7792478280728,7795269693875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28753105679815,28892745963026), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29032422034056,29174712577422)⟩,⟨powerIntervalFromScaled (1117614343321375209/1000000000000000000:ℚ) (11758260923141,11760999870242), powerIntervalFromScaled (29385281689085487/25000000000000000:ℚ) (12654354865463,12658639392749)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300)⟩,⟨powerIntervalFromScaled (578020747684483/488281250000000:ℚ) (12785907081680,12790426365216), powerIntervalFromScaled (124113847865778169/100000000000000000:ℚ) (13698106310395,13704306006678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308)⟩,⟨powerIntervalFromScaled (25059678954441287/31250000000000000:ℚ) (7246801141775,7250152840970), powerIntervalFromScaled (85211961215858169/100000000000000000:ℚ) (7918083630363,7920738170233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29032422034056,29174712577422), powerIntervalFromScaled (67337901299/41115955200:ℚ) (29313200581586,29458167800937)⟩,⟨powerIntervalFromScaled (35357722826922537/31250000000000000:ℚ) (11970844721721,11973941701619), powerIntervalFromScaled (118980082292148169/100000000000000000:ℚ) (12880638734098,12885328275978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300), powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154)⟩,⟨powerIntervalFromScaled (598053411882217077/500000000000000000:ℚ) (12980199545571,12985069106685), powerIntervalFromScaled (313496788464216017/250000000000000000:ℚ) (13905153129333,13911746641005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192)⟩,⟨powerIntervalFromScaled (405340435561917077/500000000000000000:ℚ) (7362714573191,7365952041590), powerIntervalFromScaled (215338015965166017/250000000000000000:ℚ) (8043537190525,8046052169666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (29313200581586,29458167800937), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823)⟩,⟨powerIntervalFromScaled (572628541691967077/500000000000000000:ℚ) (12184264758448,12187726649639), powerIntervalFromScaled (301042216130941017/250000000000000000:ℚ) (13107834595783,13112936546121)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456)⟩,⟨powerIntervalFromScaled (151048341608403971/125000000000000000:ℚ) (13174766024678,13179990555946), powerIntervalFromScaled (1266796384100535531/1000000000000000000:ℚ) (14112530844672,14119523253548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526)⟩,⟨powerIntervalFromScaled (102424229229403971/125000000000000000:ℚ) (7478430118954,7481550940407), powerIntervalFromScaled (870526902707535531/1000000000000000000:ℚ) (8168820474093,8171193281044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29879148902222,30029549067882)⟩,⟨powerIntervalFromScaled (144880501528378971/125000000000000000:ℚ) (12398504416316,12402338036249), powerIntervalFromScaled (1218515187643135531/1000000000000000000:ℚ) (13335925469873,13341447160068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754)⟩,⟨powerIntervalFromScaled (305156502486476909/250000000000000000:ℚ) (13369589191840,13375173309333), powerIntervalFromScaled (1279565944618926737/1000000000000000000:ℚ) (14320221586728,14327617895469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890)⟩,⟨powerIntervalFromScaled (207012098143401909/250000000000000000:ℚ) (7593930155965,7596931986382), powerIntervalFromScaled (879643889432526737/1000000000000000000:ℚ) (8293915226644,8296143325576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29879148902222,30029549067882), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502)⟩,⟨powerIntervalFromScaled (293201932302526909/250000000000000000:ℚ) (12613547276366,12617759381492), powerIntervalFromScaled (1232839589793726737/1000000000000000000:ℚ) (13564894570138,13570843269150)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250)⟩,⟨powerIntervalFromScaled (616412224258718249/500000000000000000:ℚ) (13564651899247,13570600142733), powerIntervalFromScaled (1292295612942190491/1000000000000000000:ℚ) (14528207663329,14536012795620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009)⟩,⟨powerIntervalFromScaled (418322163710018249/500000000000000000:ℚ) (7709197292058,7712077859027), powerIntervalFromScaled (888702787118090491/1000000000000000000:ℚ) (8418803421326,8420884351681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30450959891421,30606899704692)⟩,⟨powerIntervalFromScaled (593274024295718249/500000000000000000:ℚ) (12829377112251,12833974398082), powerIntervalFromScaled (1247141870686390491/1000000000000000000:ℚ) (13794725299535,13801108213918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825)⟩,⟨powerIntervalFromScaled (77811365262223183/62500000000000000:ℚ) (13759937174582,13766254007739), powerIntervalFromScaled (32624629221376873/25000000000000000:ℚ) (14736471556037,14744690356773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774)⟩,⟨powerIntervalFromScaled (52823838787398183/62500000000000000:ℚ) (7824214360896,7826971463297), powerIntervalFromScaled (22442584028749373/25000000000000000:ℚ) (8543467253932,8545398630054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30450959891421,30606899704692), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113)⟩,⟨powerIntervalFromScaled (75016549164279433/62500000000000000:ℚ) (13045977885047,13050966986217), powerIntervalFromScaled (31535545804596873/25000000000000000:ℚ) (14025401245178,14032225519120)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061)⟩,⟨powerIntervalFromScaled (157137249331182947/125000000000000000:ℚ) (13955428217288,13962118027912), powerIntervalFromScaled (658817197177289859/500000000000000000:ℚ) (14944995916548,14953633152020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263)⟩,⟨powerIntervalFromScaled (106707432054207947/125000000000000000:ℚ) (7938964417074,7941595924688), powerIntervalFromScaled (453322689587389859/500000000000000000:ℚ) (8667889138213,8669668648979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113), powerIntervalFromScaled (69117757721/41115955200:ℚ) (31028642732872,31190229582118)⟩,⟨powerIntervalFromScaled (151744720192257947/125000000000000000:ℚ) (13263333738269,13268721228601), powerIntervalFromScaled (637839639130139859/500000000000000000:ℚ) (14256906173565,14264178888923)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (211/256:ℚ) (6548367630672,6561039134145)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061), powerIntervalFromScaled (278719504657/164463820800:ℚ) (31581403717999,31748440641401)⟩,⟨powerIntervalFromScaled (255367671455160499/200000000000000000:ℚ) (14275778848898,14283088361923), powerIntervalFromScaled (1316344098920510239/1000000000000000000:ℚ) (14923683166980,14932277441959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263), powerIntervalFromScaled (108975970129/68526592000:ℚ) (27492112348542,27619946061538)⟩,⟨powerIntervalFromScaled (173948775804720499/200000000000000000:ℚ) (8158104465355,8160489541277), powerIntervalFromScaled (903494640934210239/1000000000000000000:ℚ) (8623984304783,8625817698739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (31028642732872,31190229582118), powerIntervalFromScaled (138532158179/82231910400:ℚ) (31173981990161,31336997457966)⟩,⟨powerIntervalFromScaled (247058490233760499/200000000000000000:ℚ) (13604224809033,13610247418743), powerIntervalFromScaled (1275199780577010239/1000000000000000000:ℚ) (14249101053322,14256358560889)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6548367630672,6561039134145), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (31581403717999,31748440641401), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268)⟩,⟨powerIntervalFromScaled (641451445985997933/500000000000000000:ℚ) (14374651967265,14382154848044), powerIntervalFromScaled (82662510592721827/62500000000000000:ℚ) (15027108130535,15035911289913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (27492112348542,27619946061538), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757)⟩,⟨powerIntervalFromScaled (436986877513147933/500000000000000000:ℚ) (8216044651155,8218363150359), powerIntervalFromScaled (56742856683278077/62500000000000000:ℚ) (8685192050210,8686950237885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138532158179/82231910400:ℚ) (31173981990161,31336997457966), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780)⟩,⟨powerIntervalFromScaled (621080359594097933/500000000000000000:ℚ) (13714543274363,13720774070860), powerIntervalFromScaled (80141944427171827/62500000000000000:ℚ) (14364341747056,14371824418094)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31856979293050,32026750108693)⟩,⟨powerIntervalFromScaled (1288957027319493559/1000000000000000000:ℚ) (14473568643413,14481265957644), powerIntervalFromScaled (332211502756728127/250000000000000000:ℚ) (15130587067952,15139600247218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757), powerIntervalFromScaled (328227214261/205579776000:ℚ) (27730860893592,27860909802148)⟩,⟨powerIntervalFromScaled (878188770359193559/1000000000000000000:ℚ) (8273909376707,8276160801001), powerIntervalFromScaled (228065495093103127/250000000000000000:ℚ) (8746328861781,8748011312777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780), powerIntervalFromScaled (139125443653/82231910400:ℚ) (31465763754892,31631656765782)⟩,⟨powerIntervalFromScaled (1249022971122793559/1000000000000000000:ℚ) (13825043626978,13831484235145), powerIntervalFromScaled (322334169183953127/250000000000000000:ℚ) (14479778701946,14487488255410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31856979293050,32026750108693), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505)⟩,⟨powerIntervalFromScaled (4046877308406969/3125000000000000:ℚ) (14572526833833,14580419637765), powerIntervalFromScaled (1335081597183451877/1000000000000000000:ℚ) (15234117877354,15243342202286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (27730860893592,27860909802148), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766)⟩,⟨powerIntervalFromScaled (344683163572043/390625000000000:ℚ) (8331696596731,8333880456701), powerIntervalFromScaled (916623433109551877/1000000000000000000:ℚ) (8807392626459,8808998819490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139125443653/82231910400:ℚ) (31465763754892,31631656765782), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31612206545291,31779548501929)⟩,⟨powerIntervalFromScaled (1962311226366297/1562500000000000:ℚ) (13935723946420,13942375983535), powerIntervalFromScaled (1296396454625851877/1000000000000000000:ℚ) (14595409956269,14603348103374)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505), powerIntervalFromScaled (82631034913/48371712000:ℚ) (32133851278418,32306379969334)⟩,⟨powerIntervalFromScaled (325258500394233797/250000000000000000:ℚ) (14671524504940,14679613845387), powerIntervalFromScaled (670653450857317961/500000000000000000:ℚ) (15337698466741,15347135053423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766), powerIntervalFromScaled (65905303627/41115955200:ℚ) (27970727264271,28103011323495)⟩,⟨powerIntervalFromScaled (221643528506933797/250000000000000000:ℚ) (8389404278685,8391520093663), powerIntervalFromScaled (460485018565367961/500000000000000000:ℚ) (8868381243883,8869910666746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31612206545291,31779548501929), powerIntervalFromScaled (46572909709/27410636800:ℚ) (31759017462605,31927815161917)⟩,⟨powerIntervalFromScaled (315682334615033797/250000000000000000:ℚ) (14046582322555,14053447398290), powerIntervalFromScaled (651725210486467961/500000000000000000:ℚ) (14711233558531,14719402002755)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (32133851278418,32306379969334), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607)⟩,⟨powerIntervalFromScaled (32676419789776059/25000000000000000:ℚ) (14770559632964,14778846547319), powerIntervalFromScaled (673760949254116463/500000000000000000:ℚ) (15441326753880,15450976708712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (27970727264271,28103011323495), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046)⟩,⟨powerIntervalFromScaled (22268609754408559/25000000000000000:ℚ) (8447030402624,8449077700666), powerIntervalFromScaled (462650882276066463/500000000000000000:ℚ) (8929292626226,8930744775782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46572909709/27410636800:ℚ) (31759017462605,31927815161917), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181)⟩,⟨powerIntervalFromScaled (31739335250243559/25000000000000000:ℚ) (14157616855421,14164696571850), powerIntervalFromScaled (655249276182816463/500000000000000000:ℚ) (14827247567322,14835648004411)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32412020600737,32587331219553)⟩,⟨powerIntervalFromScaled (262613816892487543/200000000000000000:ℚ) (14869630203864,14878115720112), powerIntervalFromScaled (676863280789067129/500000000000000000:ℚ) (15545000666224,15554865085937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046), powerIntervalFromScaled (110275274003/68526592000:ℚ) (28211712255784,28346251479963)⟩,⟨powerIntervalFromScaled (178979940255727543/200000000000000000:ℚ) (8504572961087,8506551278946), powerIntervalFromScaled (464809293809567129/500000000000000000:ℚ) (8990124698095,8991499080240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181), powerIntervalFromScaled (140312014601/82231910400:ℚ) (32053744241182,32225473858896)⟩,⟨powerIntervalFromScaled (255282275553207543/200000000000000000:ℚ) (14268825655126,14276121606731), powerIntervalFromScaled (658770412756217129/500000000000000000:ℚ) (14943450051207,14952084169176)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32412020600737,32587331219553), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202)⟩,⟨powerIntervalFromScaled (131907085603805571/100000000000000000:ℚ) (14968734213228,14977419349964), powerIntervalFromScaled (1359920865062450069/1000000000000000000:ℚ) (15648718140805,15658798112473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110275274003/68526592000:ℚ) (28211712255784,28346251479963), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618)⟩,⟨powerIntervalFromScaled (89904002154275571/100000000000000000:ℚ) (8562029958977,8563938842077), powerIntervalFromScaled (933920478704050069/1000000000000000000:ℚ) (9050875396396,9052171526039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140312014601/82231910400:ℚ) (32053744241182,32225473858896), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32201660383436,32374866197976)⟩,⟨powerIntervalFromScaled (128324322008255571/100000000000000000:ℚ) (14380206841704,14387720615376), powerIntervalFromScaled (1324577217239850069/1000000000000000000:ℚ) (15059839088588,15068708567728)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32691488183636,32869604852386)⟩,⟨powerIntervalFromScaled (662531041140301263/500000000000000000:ℚ) (15067869666181,15076755432618), powerIntervalFromScaled (170763097902894777/125000000000000000:ℚ) (15752477124162,15762773725214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618), powerIntervalFromScaled (332125125883/205579776000:ℚ) (28453816660772,28590631123214)⟩,⟨powerIntervalFromScaled (451582662647801263/500000000000000000:ℚ) (8619399413442,8621238415851), powerIntervalFromScaled (117275926288244777/125000000000000000:ℚ) (9111542670233,9112760071268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32201660383436,32374866197976), powerIntervalFromScaled (5636212003/3289276416:ℚ) (32349945214586,32524634065078)⟩,⟨powerIntervalFromScaled (645034457711901263/500000000000000000:ℚ) (14491758545014,14499491720061), powerIntervalFromScaled (166450963061544777/125000000000000000:ℚ) (15176412767607,15185519280486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32691488183636,32869604852386), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741)⟩,⟨powerIntervalFromScaled (1331042739267790071/1000000000000000000:ℚ) (15167034577293,15176121973282), powerIntervalFromScaled (1372278290444161651/1000000000000000000:ℚ) (15856275572230,15866789870464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332125125883/205579776000:ℚ) (28453816660772,28590631123214), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788)⟩,⟨powerIntervalFromScaled (907275586981390071/1000000000000000000:ℚ) (8676679353755,8678448038160), powerIntervalFromScaled (942479355048861651/1000000000000000000:ℚ) (9172124480788,9173262686071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3289276416:ℚ) (32349945214586,32524634065078), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603)⟩,⟨powerIntervalFromScaled (1296888442362790071/1000000000000000000:ℚ) (14603478904601,14611433052752), powerIntervalFromScaled (1338632264330361651/1000000000000000000:ℚ) (15293169186011,15302514397481)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32972254947761,33153201857703)⟩,⟨powerIntervalFromScaled (1337012803191346597/1000000000000000000:ℚ) (15266226970496,15275516986537), powerIntervalFromScaled (1378441361230662883/1000000000000000000:ℚ) (15960111450266,15970844503861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788), powerIntervalFromScaled (333424429757/205579776000:ℚ) (28697041269326,28836151102206)⟩,⟨powerIntervalFromScaled (911370781161446597/1000000000000000000:ℚ) (8733867821212,8735565758895), powerIntervalFromScaled (946736285680962883/1000000000000000000:ℚ) (9232618801210,9233677352533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603), powerIntervalFromScaled (47166195183/27410636800:ℚ) (32647621502886,32825296984694)⟩,⟨powerIntervalFromScaled (1303701779581246597/1000000000000000000:ℚ) (14715366069596,14723542755009), powerIntervalFromScaled (1345650873929762883/1000000000000000000:ℚ) (15410106451053,15419692018248)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32972254947761,33153201857703), powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515)⟩,⟨powerIntervalFromScaled (671486125177718967/500000000000000000:ℚ) (15365444878982,15374938496239), powerIntervalFromScaled (692296985104029837/500000000000000000:ℚ) (16063982732758,16074935590287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333424429757/205579776000:ℚ) (28697041269326,28836151102206), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167)⟩,⟨powerIntervalFromScaled (457725441255968967/500000000000000000:ℚ) (8790962869011,8792589639816), powerIntervalFromScaled (475489087536629837/500000000000000000:ℚ) (9293023616511,9294002064574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (32647621502886,32825296984694), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32797013239089,32976192337238)⟩,⟨powerIntervalFromScaled (655254452933968967/500000000000000000:ℚ) (14827418198595,14835818977860), powerIntervalFromScaled (676331755290179837/500000000000000000:ℚ) (15527222679364,15537050251711)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33254321810796,33438123222225)⟩,⟨powerIntervalFromScaled (1348921057176629183/1000000000000000000:ℚ) (15464686345135,15474384535452), powerIntervalFromScaled (695368046060365059/500000000000000000:ℚ) (16167887403340,16179061103786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167), powerIntervalFromScaled (111574577877/68526592000:ℚ) (28941386869005,29082812263207)⟩,⟨powerIntervalFromScaled (919515865824229183/1000000000000000000:ℚ) (8847962562154,8849517754467), powerIntervalFromScaled (477602498109465059/500000000000000000:ℚ) (9353336923458,9354234827849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32797013239089,32976192337238), powerIntervalFromScaled (142091871023/82231910400:ℚ) (32946774222295,33127463817871)⟩,⟨powerIntervalFromScaled (1317309800118029183/1000000000000000000:ℚ) (14939633459551,14948259881696), powerIntervalFromScaled (679835075842665059/500000000000000000:ℚ) (15644515996858,15654587216078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33254321810796,33438123222225), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683)⟩,⟨powerIntervalFromScaled (1354859200181893181/1000000000000000000:ℚ) (15563949420430,15573853146343), powerIntervalFromScaled (1396867701830830489/1000000000000000000:ℚ) (16271823454705,16283219027469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111574577877/68526592000:ℚ) (28941386869005,29082812263207), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691)⟩,⟨powerIntervalFromScaled (923565706002793181/1000000000000000000:ℚ) (8904864977333,8906348188051), powerIntervalFromScaled (959416722231630489/1000000000000000000:ℚ) (9413556730467,9414373659631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (32946774222295,33127463817871), powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972)⟩,⟨powerIntervalFromScaled (1324104441331793181/1000000000000000000:ℚ) (15052010029659,15060863636155), powerIntervalFromScaled (1366670774759730489/1000000000000000000:ℚ) (15761984538618,15772301038729)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33537689687482,33724369929548)⟩,⟨powerIntervalFromScaled (68039332800399779/50000000000000000:ℚ) (15663232165354,15673342380107), powerIntervalFromScaled (350747193579382311/250000000000000000:ℚ) (16375788888526,16387407353447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691), powerIntervalFromScaled (67204607501/41115955200:ℚ) (29186854244858,29330615449822)⟩,⟨powerIntervalFromScaled (46380018903234779/50000000000000000:ℚ) (8961668202829,8963079037338), powerIntervalFromScaled (240903331586232311/250000000000000000:ℚ) (9473681057506,9474416588721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972), powerIntervalFromScaled (142685156497/82231910400:ℚ) (33247404485191,33431135760669)⟩,⟨powerIntervalFromScaled (66544640430684779/50000000000000000:ℚ) (15164546095253,15173628420020), powerIntervalFromScaled (343416339357407311/250000000000000000:ℚ) (15879626448785,15890189856110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33537689687482,33724369929548), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287)⟩,⟨powerIntervalFromScaled (1366703401400918233/1000000000000000000:ℚ) (15762532649332,15772850296894), powerIntervalFromScaled (35227482116902941/25000000000000000:ℚ) (16479781715381,16491624082743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67204607501/41115955200:ℚ) (29186854244858,29330615449822), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636)⟩,⟨powerIntervalFromScaled (931619857138518233/1000000000000000000:ℚ) (9018370338411,9019708410553), powerIntervalFromScaled (24194869547775441/25000000000000000:ℚ) (9533707935989,9534361655341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (33247404485191,33431135760669), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840)⟩,⟨powerIntervalFromScaled (1337674881171818233/1000000000000000000:ℚ) (15277239851699,15286552421112), powerIntervalFromScaled (34516346935785441/25000000000000000:ℚ) (15997439880469,16008251813635)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33822359489639,34011942960170)⟩,⟨powerIntervalFromScaled (85788088325889469/62500000000000000:ℚ) (15861848950635,15872374965709), powerIntervalFromScaled (56607968324650771/40000000000000000:ℚ) (16583799954658,16595867225209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636), powerIntervalFromScaled (337322341379/205579776000:ℚ) (29433444179438,29579561503005)⟩,⟨powerIntervalFromScaled (58476507403976969/62500000000000000:ℚ) (9074969495239,9076234427290), powerIntervalFromScaled (38878442495990771/40000000000000000:ℚ) (9593635408684,9594206911038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840), powerIntervalFromScaled (47759480657/27410636800:ℚ) (33549513400152,33736314005110)⟩,⟨powerIntervalFromScaled (84028164894789469/62500000000000000:ℚ) (15390089503294,15399633836190), powerIntervalFromScaled (55505452504410771/40000000000000000:ℚ) (16115422995631,16126485065580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33822359489639,34011942960170), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279)⟩,⟨powerIntervalFromScaled (1378504668408528271/1000000000000000000:ℚ) (15961179156306,15971914464349), powerIntervalFromScaled (710644259980906199/500000000000000000:ℚ) (16687841634494,16700134799455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337322341379/205579776000:ℚ) (29433444179438,29579561503005), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640)⟩,⟨powerIntervalFromScaled (939613137388428271/1000000000000000000:ℚ) (9131463795756,9132655218396), powerIntervalFromScaled (488056070698956199/500000000000000000:ℚ) (9653461529615,9653950418593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (33549513400152,33736314005110), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856)⟩,⟨powerIntervalFromScaled (1351220059459828271/1000000000000000000:ℚ) (15503093263159,15512870870840), powerIntervalFromScaled (697306320459756199/500000000000000000:ℚ) (16233573964994,16244887774982)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34108332126189,34300843291504)⟩,⟨powerIntervalFromScaled (346097286012649597/250000000000000000:ℚ) (16060521362084,16071466879319), powerIntervalFromScaled (713683597824770263/500000000000000000:ℚ) (16791904791689,16804424832771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640), powerIntervalFromScaled (6639640103/4030976000:ℚ) (29681157452820,29829651261083)⟩,⟨powerIntervalFromScaled (235896722342649597/250000000000000000:ℚ) (9187851373605,9188968925891), powerIntervalFromScaled (490123996303720263/500000000000000000:ℚ) (9713184363964,9713590251913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856), powerIntervalFromScaled (28774345489/16446382080:ℚ) (33853102071983,34042999739207)⟩,⟨powerIntervalFromScaled (339495781028524597/250000000000000000:ℚ) (15616249353146,15626261739388), powerIntervalFromScaled (700791420209920263/500000000000000000:ℚ) (16351890967944,16363458113550)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34108332126189,34300843291504), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543)⟩,⟨powerIntervalFromScaled (27805256346242743/20000000000000000:ℚ) (16159873672322,16171030305756), powerIntervalFromScaled (716717605363816839/500000000000000000:ℚ) (16895987471625,16908735361041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6639640103/4030976000:ℚ) (29681157452820,29829651261083), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720)⟩,⟨powerIntervalFromScaled (18950906999504743/20000000000000000:ℚ) (9244130373527,9245173702868), powerIntervalFromScaled (492184294922666839/500000000000000000:ℚ) (9772801987985,9773124495957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (33853102071983,34042999739207), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042)⟩,⟨powerIntervalFromScaled (27294796237830743/20000000000000000:ℚ) (15729556003736,15739804664792), powerIntervalFromScaled (704273444638766839/500000000000000000:ℚ) (16470372192425,16482194261550)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543), powerIntervalFromScaled (289849574893/164463820800:ℚ) (34395608503173,34591071897906)⟩,⟨powerIntervalFromScaled (1396125665468968679/1000000000000000000:ℚ) (16259234199914,16270602847349), powerIntervalFromScaled (359873135213930017/250000000000000000:ℚ) (17000087728209,17013064428688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720), powerIntervalFromScaled (339920949127/205579776000:ℚ) (29929994842620,30080885559770)⟩,⟨powerIntervalFromScaled (951488494874068679/1000000000000000000:ℚ) (9300298951267,9301267713393), powerIntervalFromScaled (247118476760530017/250000000000000000:ℚ) (9832312488909,9832551246629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042), powerIntervalFromScaled (144465012919/82231910400:ℚ) (34158171601741,34351194146995)⟩,⟨powerIntervalFromScaled (1371490102502868679/1000000000000000000:ℚ) (15843011453938,15853497878546), powerIntervalFromScaled (353876191441155017/250000000000000000:ℚ) (16589015834857,16601094407736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (34395608503173,34591071897906), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913)⟩,⟨powerIntervalFromScaled (1401977665900456541/1000000000000000000:ℚ) (16358601066224,16370182616274), powerIntervalFromScaled (180692395225344879/125000000000000000:ℚ) (17104203623777,17117410088578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (29929994842620,30080885559770), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292)⟩,⟨powerIntervalFromScaled (955416299845156541/1000000000000000000:ℚ) (9356355273493,9357249132432), powerIntervalFromScaled (124070489780082379/125000000000000000:ℚ) (9891713964851,9891868610694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (34158171601741,34351194146995), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454)⟩,⟨powerIntervalFromScaled (1378233975757256541/1000000000000000000:ℚ) (15956613951210,15967339620599), powerIntervalFromScaled (177807056032107379/125000000000000000:ℚ) (16707820100029,16720156749230)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34684189523774,34882629750695)⟩,⟨powerIntervalFromScaled (1407818796088263287/1000000000000000000:ℚ) (16457972401009,16469767733117), powerIntervalFromScaled (1451575049447253797/1000000000000000000:ℚ) (17208333229045,17221770401971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292), powerIntervalFromScaled (341220253001/205579776000:ℚ) (30179957124010,30333265232185)⟩,⟨powerIntervalFromScaled (959328740771163287/1000000000000000000:ℚ) (9412297517698,9413116145744), powerIntervalFromScaled (996638597596253797/1000000000000000000:ℚ) (9951004524739,9951074705701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454), powerIntervalFromScaled (48352766131/27410636800:ℚ) (34464723086771,34660898408562)⟩,⟨powerIntervalFromScaled (1384971411560663287/1000000000000000000:ℚ) (16070361751352,16081328139248), powerIntervalFromScaled (1429401915233953797/1000000000000000000:ℚ) (16826783201027,16839379491459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34684189523774,34882629750695), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34828969556898,35028907447196)⟩,⟨powerIntervalFromScaled (1413649033615122763/1000000000000000000:ℚ) (16557346342341,16569356326791), powerIntervalFromScaled (182200022471941801/125000000000000000:ℚ) (17312474623022,17326143438435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (30179957124010,30333265232185), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30305360340629,30459884843186)⟩,⟨powerIntervalFromScaled (963225793638722763/1000000000000000000:ℚ) (9468123872112,9468866949799), powerIntervalFromScaled (125087239921816801/125000000000000000:ℚ) (10010167659879,10010182288214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (34464723086771,34660898408562), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217)⟩,⟨powerIntervalFromScaled (1391702389914822763/1000000000000000000:ℚ) (16184253118415,16195461691046), powerIntervalFromScaled (179542643159704301/125000000000000000:ℚ) (16945903359127,16958760848042)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34828969556898,35028907447196), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34974076088334,35175517818173)⟩,⟨powerIntervalFromScaled (1419468356165127341/1000000000000000000:ℚ) (16656721036556,16668946534488), powerIntervalFromScaled (182951816110106947/125000000000000000:ℚ) (17416625892944,17430527275778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30305360340629,30459884843186), powerIntervalFromScaled (913385485/548212736:ℚ) (30431045069738,30586791108873)⟩,⟨powerIntervalFromScaled (967107434538227341/1000000000000000000:ℚ) (9523832535630,9524499751705), powerIntervalFromScaled (125592732243856947/125000000000000000:ℚ) (10069145612069,10069245385536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34772757620725,34972113700076)⟩,⟨powerIntervalFromScaled (1398426890917627341/1000000000000000000:ℚ) (16298286324627,16309738540731), powerIntervalFromScaled (180409264633894447/125000000000000000:ℚ) (17065178803710,17078299040714)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34974076088334,35175517818173), powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195)⟩,⟨powerIntervalFromScaled (1425276741521498077/1000000000000000000:ℚ) (16756094638159,16768536501589), powerIntervalFromScaled (73480903648153557/50000000000000000:ℚ) (17520785134213,17534919999987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (913385485/548212736:ℚ) (30431045069738,30586791108873), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666)⟩,⟨powerIntervalFromScaled (970973639661898077/1000000000000000000:ℚ) (9579421717709,9580012769103), powerIntervalFromScaled (50438519390508557/50000000000000000:ℚ) (10128006711636,10128191957536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34772757620725,34972113700076), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550)⟩,⟨powerIntervalFromScaled (1405144894760598077/1000000000000000000:ℚ) (16412459650280,16424156961111), powerIntervalFromScaled (72510040469928557/50000000000000000:ℚ) (17184607772186,17197992299237)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195), powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35265269094376,35469737065646)⟩,⟨powerIntervalFromScaled (715537083783511509/500000000000000000:ℚ) (16855465309782,16868124381611), powerIntervalFromScaled (737805394163508497/500000000000000000:ℚ) (17624950450317,17639319705151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666), powerIntervalFromScaled (343818860749/205579776000:ℚ) (30683259450141,30841464017823)⟩,⟨powerIntervalFromScaled (487412192651961509/500000000000000000:ℚ) (9634889638305,9635404230106), powerIntervalFromScaled (506391741772358497/500000000000000000:ℚ) (10186749118380,10187020155501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550), powerIntervalFromScaled (8602639373/4837171200:ℚ) (35082276293593,35284841193814)⟩,⟨powerIntervalFromScaled (705928190864911509/500000000000000000:ℚ) (16526771383676,16538715233008), powerIntervalFromScaled (728560600571908497/500000000000000000:ℚ) (17304188509901,17317838861320)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35265269094376,35469737065646), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35411355792662,35617346182725)⟩,⟨powerIntervalFromScaled (1436860612281889053/1000000000000000000:ℚ) (16954831222087,16967708336123), powerIntervalFromScaled (1481592651382060011/1000000000000000000:ℚ) (17729119952774,17743724493404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343818860749/205579776000:ℚ) (30683259450141,30841464017823), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30809789293422,30969230867447)⟩,⟨powerIntervalFromScaled (978659647858389053/1000000000000000000:ℚ) (9690234527770,9690672373193), powerIntervalFromScaled (1016781119854260011/1000000000000000000:ℚ) (10245371002469,10245728141113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (35082276293593,35284841193814), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797)⟩,⟨powerIntervalFromScaled (1418561332203589053/1000000000000000000:ℚ) (16641219821008,16653411645147), powerIntervalFromScaled (1464035271289260011/1000000000000000000:ℚ) (17423919270049,17437836972520)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35411355792662,35617346182725), powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35557769436623,35765288455446)⟩,⟨powerIntervalFromScaled (1442636053744158527/1000000000000000000:ℚ) (17054190553732,17067286534698), powerIntervalFromScaled (74378181932065433/50000000000000000:ℚ) (17833291761066,17848132474855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30809789293422,30969230867447), powerIntervalFromScaled (345118164623/205579776000:ℚ) (30936601033165,31097284784481)⟩,⟨powerIntervalFromScaled (982479403820158527/1000000000000000000:ℚ) (9745454626800,9745815447162), powerIntervalFromScaled (51038163577240433/50000000000000000:ℚ) (10303870544356,10304314086365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797), powerIntervalFromScaled (9789210321/5482127360:ℚ) (35393280191734,35599082058193)⟩,⟨powerIntervalFromScaled (1425259726652758527/1000000000000000000:ℚ) (16755803266308,16768244494091), powerIntervalFromScaled (73547149945800433/50000000000000000:ℚ) (17543798313606,17557984886186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35557769436623,35765288455446), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639)⟩,⟨powerIntervalFromScaled (144840047012812663/100000000000000000:ℚ) (17153541491280,17166857154836), powerIntervalFromScaled (1493523726720247009/1000000000000000000:ℚ) (17937464002566,17952541767522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345118164623/205579776000:ℚ) (30936601033165,31097284784481), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712)⟩,⟨powerIntervalFromScaled (98628362978232663/100000000000000000:ℚ) (9800548186333,9800831711020), powerIntervalFromScaled (1024729913527547009/1000000000000000000:ℚ) (10362245934698,10362776173484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (35393280191734,35599082058193), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454)⟩,⟨powerIntervalFromScaled (143195154563922663/100000000000000000:ℚ) (16870520031340,16883212084149), powerIntervalFromScaled (1477844363201747009/1000000000000000000:ℚ) (17663823909231,17678280863352)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35998973155744,36211115404842)⟩,⟨powerIntervalFromScaled (361297338475024851/250000000000000000:ℚ) (17098174902789,17111368038364), powerIntervalFromScaled (757183569062798209/500000000000000000:ℚ) (18303262903664,18319179942859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31318728586651,31483169967131)⟩,⟨powerIntervalFromScaled (245276954158249851/250000000000000000:ℚ) (9725614996324,9726003542237), powerIntervalFromScaled (520786297177248209/500000000000000000:ℚ) (10611260144916,10612165496395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197)⟩,⟨powerIntervalFromScaled (357418071002949851/250000000000000000:ℚ) (16831419469742,16844025903591), powerIntervalFromScaled (750291972380548209/500000000000000000:ℚ) (18061110457135,18076470719456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35998973155744,36211115404842), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318)⟩,⟨powerIntervalFromScaled (728287598898756227/500000000000000000:ℚ) (17294744416479,17308373730541), powerIntervalFromScaled (190787418503216503/125000000000000000:ℚ) (18513710635786,18530115306225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31318728586651,31483169967131), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876)⟩,⟨powerIntervalFromScaled (494275370444106227/500000000000000000:ℚ) (9833427351659,9833664535474), powerIntervalFromScaled (131185701397691503/125000000000000000:ℚ) (10728890032402,10729975519423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197), powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914)⟩,⟨powerIntervalFromScaled (721467601304656227/500000000000000000:ℚ) (17059341995762,17072449347020), powerIntervalFromScaled (189303812348166503/125000000000000000:ℚ) (18304378398973,18320298013739)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36591828759640,36810222765146)⟩,⟨powerIntervalFromScaled (1467916466347186627/1000000000000000000:ℚ) (17491243129177,17505311682817), powerIntervalFromScaled (1538187638760548127/1000000000000000000:ℚ) (18724132214744,18741027903174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31832184326042,32001708705638)⟩,⟨powerIntervalFromScaled (995931044919386627/1000000000000000000:ℚ) (9940700950728,9940785846533), powerIntervalFromScaled (1057336232809748127/1000000000000000000:ℚ) (10845993297176,10847259958278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727)⟩,⟨powerIntervalFromScaled (1456171382313986627/1000000000000000000:ℚ) (17287760753357,17301374515617), powerIntervalFromScaled (1528251327918648127/1000000000000000000:ℚ) (18548209311212,18564694248974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36591828759640,36810222765146), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517)⟩,⟨powerIntervalFromScaled (369803247484779879/250000000000000000:ℚ) (17687656947839,17702167730750), powerIntervalFromScaled (1550031827505863867/1000000000000000000:ℚ) (18934512982071,18951903000717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31832184326042,32001708705638), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646)⟩,⟨powerIntervalFromScaled (250812136644829879/250000000000000000:ℚ) (10047354086629,10047422342063), powerIntervalFromScaled (1065124262918763867/1000000000000000000:ℚ) (10962555880220,10964004687312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020)⟩,⟨powerIntervalFromScaled (367345168098279879/250000000000000000:ℚ) (17516662627352,17530788235135), powerIntervalFromScaled (1542046269556163867/1000000000000000000:ℚ) (18792589665993,18809645836311)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517), powerIntervalFromScaled (751057854043/411159552000:ℚ) (37189929674110,37414675868761)⟩,⟨powerIntervalFromScaled (1490464600407263511/1000000000000000000:ℚ) (17883971898875,17898927829603), powerIntervalFromScaled (1561831732989871391/1000000000000000000:ℚ) (19144838398337,19162725985135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32350162579945,32524853606681)⟩,⟨powerIntervalFromScaled (1010503065204063511/1000000000000000000:ℚ) (10153356022347,10153578230011), powerIntervalFromScaled (1072849506781871391/1000000000000000000:ℚ) (11078563876957,11080195735773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469)⟩,⟨powerIntervalFromScaled (1482562923477663511/1000000000000000000:ℚ) (17746034617536,17760677446400), powerIntervalFromScaled (1555815162560671391/1000000000000000000:ℚ) (19037506049378,19055139300914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (37189929674110,37414675868761), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360)⟩,⟨powerIntervalFromScaled (750835565502950849/500000000000000000:ℚ) (18080174126319,18095578052521), powerIntervalFromScaled (1573587175466469141/1000000000000000000:ℚ) (19355094041339,19373482360178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32350162579945,32524853606681), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093)⟩,⟨powerIntervalFromScaled (508847210794700849/500000000000000000:ℚ) (10258778573500,10259155472630), powerIntervalFromScaled (1080511771239769141/1000000000000000000:ℚ) (11194003535173,11195819285721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069)⟩,⟨powerIntervalFromScaled (747858993769600849/500000000000000000:ℚ) (17975863836394,17991029203052), powerIntervalFromScaled (1569557847237369141/1000000000000000000:ℚ) (19282945159130,19301161279740)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37793282925772,38024482274967)⟩,⟨powerIntervalFromScaled (302566483277337951/200000000000000000:ℚ) (18276249890063,18292104588765), powerIntervalFromScaled (1585297976691788829/1000000000000000000:ℚ) (19565265604387,19584157745344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32872669379842,33052611154819)⟩,⟨powerIntervalFromScaled (204964487593437951/200000000000000000:ℚ) (10363608811080,10364141079623), powerIntervalFromScaled (1088110864676988829/1000000000000000000:ℚ) (11308861253031,11310861670050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069), powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154)⟩,⟨powerIntervalFromScaled (301769143573677951/200000000000000000:ℚ) (18206137506939,18221830669368), powerIntervalFromScaled (1583274165310488829/1000000000000000000:ℚ) (19528893802592,19547698519423)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37793282925772,38024482274967), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (761974146288487231/500000000000000000:ℚ) (18472185564155,18488493742006), powerIntervalFromScaled (1596963959900207491/1000000000000000000:ℚ) (19775338894624,19794737874212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32872669379842,33052611154819), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (515943468991987231/500000000000000000:ℚ) (10467833955298,10468522210378), powerIntervalFromScaled (1095646596996807491/1000000000000000000:ℚ) (11423123577131,11425309370549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (760972984526537231/500000000000000000:ℚ) (18436842960588,18453069118145), powerIntervalFromScaled (1596963959900207491/1000000000000000000:ℚ) (19775338894624,19794737874212)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T12Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T12Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T12Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T12Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T12Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T12Pack4Fast.wy smallRowParametersB8T12Pack4Fast.wz smallRowParametersB8T12Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T13Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(6278486273129/8000000000000:ℚ),(3974670273129/8000000000000:ℚ),(24797/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (12240313/401523000:ℚ) (4787841776,4957913770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (567331596679101391/1000000000000000000:ℚ) (4374396558936,4379593094321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (747574441/6424368000:ℚ) (89981791533,91938284391)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4787841776,4957913770), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (229040667366510057/500000000000000000:ℚ) (3201928847373,3207169135079), powerIntervalFromScaled (880076339354802759/1000000000000000000:ℚ) (8299863735524,8302084885571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (89981791533,91938284391), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (212852270006660057/500000000000000000:ℚ) (2877229246324,2882380645140), powerIntervalFromScaled (871556944379102759/1000000000000000000:ℚ) (8182923762784,8185280391875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884)⟩,⟨powerIntervalFromScaled (203457923497060057/500000000000000000:ℚ) (2693880178117,2698958477519), powerIntervalFromScaled (868954268947402759/1000000000000000000:ℚ) (8147302799618,8149700222150)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (2071358941/6424368000:ℚ) (838398798581,847942489351)⟩,⟨powerIntervalFromScaled (99255239449124271/125000000000000000:ℚ) (7143319033738,7146770466962), powerIntervalFromScaled (211665632952789257/250000000000000000:ℚ) (7844223276902,7846958652164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1174649797530,1186193122647)⟩,⟨powerIntervalFromScaled (95027106532924271/125000000000000000:ℚ) (6703809485366,6707660156842), powerIntervalFromScaled (203626631555614257/250000000000000000:ℚ) (7413452636553,7416639277255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678)⟩,⟨powerIntervalFromScaled (92287663557536771/125000000000000000:ℚ) (6423775472601,6427859117726), powerIntervalFromScaled (198955657420989257/250000000000000000:ℚ) (7166699042779,7170128129752)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (2071358941/6424368000:ℚ) (838398798581,847942489351), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1034246746945,1045017580251)⟩,⟨powerIntervalFromScaled (403497597785649461/500000000000000000:ℚ) (7313936763197,7317222622744), powerIntervalFromScaled (429688801268215701/500000000000000000:ℚ) (8016655464715,8019200586170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1174649797530,1186193122647), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897)⟩,⟨powerIntervalFromScaled (386066417603349461/500000000000000000:ℚ) (6857638695766,6861354201332), powerIntervalFromScaled (412876251320765701/500000000000000000:ℚ) (7563235966953,7566269666731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111)⟩,⟨powerIntervalFromScaled (373416106042649461/500000000000000000:ℚ) (6532335371224,6536330738076), powerIntervalFromScaled (401970978450515701/500000000000000000:ℚ) (7273606194642,7276931712762)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1034246746945,1045017580251), powerIntervalFromScaled (497627963/1284873600:ℚ) (1252613741438,1264552102479)⟩,⟨powerIntervalFromScaled (163046191312347449/200000000000000000:ℚ) (7423072785040,7426249732317), powerIntervalFromScaled (54214299857754901/62500000000000000:ℚ) (8126447490772,8128868693377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897), powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584)⟩,⟨powerIntervalFromScaled (155951330950247449/200000000000000000:ℚ) (6956632147737,6960258045126), powerIntervalFromScaled (52046468346392401/62500000000000000:ℚ) (7656821415134,7659757391311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976)⟩,⟨powerIntervalFromScaled (150161945902407449/200000000000000000:ℚ) (6583146380241,6587099536879), powerIntervalFromScaled (50471601862623651/62500000000000000:ℚ) (7321214967459,7324493636041)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1252613741438,1264552102479), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1370360949703,1382854117414)⟩,⟨powerIntervalFromScaled (207787229050721751/250000000000000000:ℚ) (7635443633306,7638402077866), powerIntervalFromScaled (858500985537456399/1000000000000000000:ℚ) (8004729649793,8007288102214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1725122450205,1739020763859)⟩,⟨powerIntervalFromScaled (198883062889596751/250000000000000000:ℚ) (7162884863894,7166317603878), powerIntervalFromScaled (823179546338856399/1000000000000000000:ℚ) (7528884116825,7531953271739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2032867844007,2047710066134)⟩,⟨powerIntervalFromScaled (191165830332721751/250000000000000000:ℚ) (6761082715387,6764883647897), powerIntervalFromScaled (794330501654856399/1000000000000000000:ℚ) (7147106412980,7150554233727)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1370360949703,1382854117414), powerIntervalFromScaled (674132563/1606092000:ℚ) (1493877554261,1506902845995)⟩,⟨powerIntervalFromScaled (415856383011395613/500000000000000000:ℚ) (7643000766312,7645951278005), powerIntervalFromScaled (26844844392956779/31250000000000000:ℚ) (8011994191127,8014544526099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1725122450205,1739020763859), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972)⟩,⟨powerIntervalFromScaled (398032421462545613/500000000000000000:ℚ) (7169881053980,7173307091168), powerIntervalFromScaled (25736214703888029/31250000000000000:ℚ) (7533945428664,7537009373809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2032867844007,2047710066134), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475)⟩,⟨powerIntervalFromScaled (381603772237395613/500000000000000000:ℚ) (6742314555954,6746131864644), powerIntervalFromScaled (24774510348256779/31250000000000000:ℚ) (7126821973077,7130289107902)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1493877554261,1506902845995), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1623206923548,1636739204609)⟩,⟨powerIntervalFromScaled (166219977354618207/200000000000000000:ℚ) (7634786615673,7637745749410), powerIntervalFromScaled (214599155586230681/250000000000000000:ℚ) (8003310227101,8005870264492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1977715809096,1992405576834)⟩,⟨powerIntervalFromScaled (159106649910118207/200000000000000000:ℚ) (7162897971642,7166330699077), powerIntervalFromScaled (205719203678130681/250000000000000000:ℚ) (7524845544861,7527918853305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2325987520113,2341529232127)⟩,⟨powerIntervalFromScaled (152124176804258207/200000000000000000:ℚ) (6709007329246,6712853515526), powerIntervalFromScaled (197527421503680681/250000000000000000:ℚ) (7091775747021,7095276056240)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1623206923548,1636739204609), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1758391088591,1772402832515)⟩,⟨powerIntervalFromScaled (829310693248919711/1000000000000000000:ℚ) (7610822740435,7613806955542), powerIntervalFromScaled (856586251113457037/1000000000000000000:ℚ) (7978700334973,7981287795034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1977715809096,1992405576834), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476)⟩,⟨powerIntervalFromScaled (793939265452819711/1000000000000000000:ℚ) (7141972014141,7145424731484), powerIntervalFromScaled (821135362558657037/1000000000000000000:ℚ) (7501627053183,7504724180660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2325987520113,2341529232127), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175)⟩,⟨powerIntervalFromScaled (756904805782919711/1000000000000000000:ℚ) (6661248008027,6665135187693), powerIntervalFromScaled (786308191456957037/1000000000000000000:ℚ) (7042057858892,7045604804008)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1758391088591,1772402832515), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1899470831816,1913932177103)⟩,⟨powerIntervalFromScaled (826345871769133409/1000000000000000000:ℚ) (7571165085052,7574190569222), powerIntervalFromScaled (853604673015451489/1000000000000000000:ℚ) (7938221239561,7940853568280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493)⟩,⟨powerIntervalFromScaled (791284900330133409/1000000000000000000:ℚ) (7107168042843,7110653812400), powerIntervalFromScaled (818336740066351489/1000000000000000000:ℚ) (7464360791617,7467495933597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175), powerIntervalFromScaled (1492320573/2741063680:ℚ) (2640676328062,2656780911587)⟩,⟨powerIntervalFromScaled (752060998320733409/1000000000000000000:ℚ) (6599156360176,6603096100067), powerIntervalFromScaled (781381722841051489/1000000000000000000:ℚ) (6977790878026,6981397359561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1899470831816,1913932177103), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2046485767029,2061364570645)⟩,⟨powerIntervalFromScaled (822206384790776779/1000000000000000000:ℚ) (7515904143195,7518986636492), powerIntervalFromScaled (849452965624916351/1000000000000000000:ℚ) (7881963975126,7884658169672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2249166225703,2264541891493), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511)⟩,⟨powerIntervalFromScaled (787572388504176779/1000000000000000000:ℚ) (7058579464790,7062110968158), powerIntervalFromScaled (814483426236216351/1000000000000000000:ℚ) (7413145942418,7416332891856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1492320573/2741063680:ℚ) (2640676328062,2656780911587), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922)⟩,⟨powerIntervalFromScaled (746091381563076779/1000000000000000000:ℚ) (6522885278105,6526888433024), powerIntervalFromScaled (775332416000316351/1000000000000000000:ℚ) (6899130139187,6902808334859)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2046485767029,2061364570645), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2358474252600,2374082667771)⟩,⟨powerIntervalFromScaled (400479420530920491/500000000000000000:ℚ) (7234269685299,7237633575480), powerIntervalFromScaled (852943948619227123/1000000000000000000:ℚ) (7929259748727,7931901970748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602)⟩,⟨powerIntervalFromScaled (383766602039370491/500000000000000000:ℚ) (6798129814049,6801898201880), powerIntervalFromScaled (818389588238827123/1000000000000000000:ℚ) (7465063973391,7468198400537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3153671245685,3170333339866)⟩,⟨powerIntervalFromScaled (360666886926170491/500000000000000000:ℚ) (6209564749971,6213814821177), powerIntervalFromScaled (776974102063427123/1000000000000000000:ℚ) (6920449683252,6924108568620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2358474252600,2374082667771), powerIntervalFromScaled (882523/1606092:ℚ) (2694652669069,2710835959806)⟩,⟨powerIntervalFromScaled (49100879452957877/62500000000000000:ℚ) (7032991682777,7036547077880), powerIntervalFromScaled (837682613078085881/1000000000000000000:ℚ) (7723157096722,7726022809114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054)⟩,⟨powerIntervalFromScaled (47117312670157877/62500000000000000:ℚ) (6622413870885,6626334021184), powerIntervalFromScaled (804314111038385881/1000000000000000000:ℚ) (7278518266043,7281838971058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3153671245685,3170333339866), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837)⟩,⟨powerIntervalFromScaled (43917805121514127/62500000000000000:ℚ) (5976780572350,5981199463501), powerIntervalFromScaled (758162913769585881/1000000000000000000:ℚ) (6677405292539,6681278658691)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2694652669069,2710835959806), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (442818473806531759/1000000000000000000:ℚ) (3047501695478,3052705917762), powerIntervalFromScaled (429112366546662769/500000000000000000:ℚ) (8000972568686,8003535215588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (442818473806531759/1000000000000000000:ℚ) (3047501695478,3052705917762), powerIntervalFromScaled (413262109455362769/500000000000000000:ℚ) (7573548826404,7576571838376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (341551153898231759/1000000000000000000:ℚ) (2086626104182,2091326573834), powerIntervalFromScaled (387679755506512769/500000000000000000:ℚ) (6899481837157,6903159715042)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4112515569967/5000000000000:ℚ) (7519861154107,7522939584535)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22741500694215,22827371409908)⟩,⟨powerIntervalFromScaled (161733600507058537/500000000000000000:ℚ) (1927443879048,1932005894811), powerIntervalFromScaled (907912264523202759/1000000000000000000:ℚ) (8685562654517,8687320384940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130)⟩,⟨powerIntervalFromScaled (76729793086858537/500000000000000000:ℚ) (649526366766,652081374648), powerIntervalFromScaled (669624516245402759/1000000000000000000:ℚ) (5571055275181,5575736990083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236)⟩,⟨powerIntervalFromScaled (205897208952658537/500000000000000000:ℚ) (2741122032910,2746220834300), powerIntervalFromScaled (982188539456002759/1000000000000000000:ℚ) (9741246291845,9741612998127)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22741500694215,22827371409908), powerIntervalFromScaled (978180511/642436800:ℚ) (25005937331189,25111290047671)⟩,⟨powerIntervalFromScaled (648213610612474001/1000000000000000000:ℚ) (5313128537262,5317955468050), powerIntervalFromScaled (980567113577097333/1000000000000000000:ℚ) (9717797370441,9718196825423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22273144858664,22355113016203)⟩,⟨powerIntervalFromScaled (411847821847574001/1000000000000000000:ℚ) (2741640599791,2746739619702), powerIntervalFromScaled (704949410430297333/1000000000000000000:ℚ) (6004898015054,6009297195775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504)⟩,⟨powerIntervalFromScaled (721867178686774001/1000000000000000000:ℚ) (6216263998795,6220509023911), powerIntervalFromScaled (1045641065060397333/1000000000000000000:ℚ) (10671688675935,10672686332929)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (25005937331189,25111290047671), powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655)⟩,⟨powerIntervalFromScaled (385294640800710057/500000000000000000:ℚ) (6837650404095,6841383755105), powerIntervalFromScaled (281832029223555251/250000000000000000:ℚ) (11907418481837,11910408065923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22273144858664,22355113016203), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219)⟩,⟨powerIntervalFromScaled (248655017174460057/500000000000000000:ℚ) (3609652524658,3614937887972), powerIntervalFromScaled (202952380062655251/250000000000000000:ℚ) (7377671977612,7380894514163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597)⟩,⟨powerIntervalFromScaled (417545270647210057/500000000000000000:ℚ) (7688321398999,7691224112252), powerIntervalFromScaled (295487226222105251/250000000000000000:ℚ) (12757007037522,12761474580815)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29886015844033,30036482237187)⟩,⟨powerIntervalFromScaled (55867730243704433/62500000000000000:ℚ) (8490491854582,8492487104170), powerIntervalFromScaled (1275374032880201391/1000000000000000000:ℚ) (14251937325344,14259200358498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347)⟩,⟨powerIntervalFromScaled (36323049198966933/62500000000000000:ℚ) (4530895670924,4536049160356), powerIntervalFromScaled (917358625596201391/1000000000000000000:ℚ) (8817699049438,8819292311546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430)⟩,⟨powerIntervalFromScaled (59250120440679433/62500000000000000:ℚ) (9250628658842,9251663386291), powerIntervalFromScaled (1318275348004501391/1000000000000000000:ℚ) (14955586558775,14964245158287)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29886015844033,30036482237187), powerIntervalFromScaled (2164751459/1284873600:ℚ) (31179837299456,31342910388151)⟩,⟨powerIntervalFromScaled (27056831203813559/25000000000000000:ℚ) (11220594924359,11222453277769), powerIntervalFromScaled (645473679431789859/500000000000000000:ℚ) (14506134478466,14513896018486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354)⟩,⟨powerIntervalFromScaled (18189432277791059/25000000000000000:ℚ) (6288121735167,6292311985514), powerIntervalFromScaled (455351266291939859/500000000000000000:ℚ) (8724527815732,8726237344535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856)⟩,⟨powerIntervalFromScaled (28119083923733559/25000000000000000:ℚ) (11867978670033,11870901718293), powerIntervalFromScaled (663754710517039859/500000000000000000:ℚ) (15108424191069,15117392302716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (31179837299456,31342910388151), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32503389777367,32679616582891)⟩,⟨powerIntervalFromScaled (1147410749047893181/1000000000000000000:ℚ) (12217654076549,12221173547233), powerIntervalFromScaled (681477548955967129/500000000000000000:ℚ) (15699602193102,15709788277703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27413357031380,27540462125354), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586)⟩,⟨powerIntervalFromScaled (770762722240293181/1000000000000000000:ℚ) (6839895463501,6843626814309), powerIntervalFromScaled (479911465640717129/500000000000000000:ℚ) (9419371183272,9420180264668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517)⟩,⟨powerIntervalFromScaled (1183615541608393181/1000000000000000000:ℚ) (12783217661696,12787732126343), powerIntervalFromScaled (696427913637267129/500000000000000000:ℚ) (16203795119347,16215045363455)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32503389777367,32679616582891), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33856775513262,34046710732608)⟩,⟨powerIntervalFromScaled (1212755793319856541/1000000000000000000:ℚ) (13244209221483,13249561451576), powerIntervalFromScaled (358805713655882311/250000000000000000:ℚ) (16926688766932,16939504041563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783)⟩,⟨powerIntervalFromScaled (813511036412556541/1000000000000000000:ℚ) (7400239327039,7403439252502), powerIntervalFromScaled (252135639510257311/250000000000000000:ℚ) (10124675008495,10124855403236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517), powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323)⟩,⟨powerIntervalFromScaled (1242358867921656541/1000000000000000000:ℚ) (13717730092227,13723966921755), powerIntervalFromScaled (364534603898757311/250000000000000000:ℚ) (17321787342287,17335476916110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33856775513262,34046710732608), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35240095170988,35444301079301)⟩,⟨powerIntervalFromScaled (127830107779202663/100000000000000000:ℚ) (14299606726594,14306962750206), powerIntervalFromScaled (1507742182307853797/1000000000000000000:ℚ) (18186745027040,18202393578571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688)⟩,⟨powerIntervalFromScaled (85581226701422663/100000000000000000:ℚ) (7968186196503,7970785339237), powerIntervalFromScaled (1056850148246553797/1000000000000000000:ℚ) (10838731083476,10839986455818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920)⟩,⟨powerIntervalFromScaled (130098439918922663/100000000000000000:ℚ) (14670709740686,14678797459673), powerIntervalFromScaled (1523347018469753797/1000000000000000000:ℚ) (18461570368689,18477853901393)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35240095170988,35444301079301), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36653447895377,36872494251376)⟩,⟨powerIntervalFromScaled (336009907768479879/250000000000000000:ℚ) (15383236798674,15392767023826), powerIntervalFromScaled (790252511389498209/500000000000000000:ℚ) (19479161348894,19497846685691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809)⟩,⟨powerIntervalFromScaled (224414206632704879/250000000000000000:ℚ) (8542821238437,8544753396316), powerIntervalFromScaled (552367437111148209/500000000000000000:ℚ) (11561404726376,11563817063883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133)⟩,⟨powerIntervalFromScaled (339870890839104879/250000000000000000:ℚ) (15641388866370,15651453573292), powerIntervalFromScaled (794235945177348209/500000000000000000:ℚ) (19622349672798,19641379218825)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36653447895377,36872494251376), powerIntervalFromScaled (23523028523/12848736000:ℚ) (37371417237323,37598099790137)⟩,⟨powerIntervalFromScaled (724011476566300849/500000000000000000:ℚ) (17147029371643,17160330610295), powerIntervalFromScaled (1580174125127471391/1000000000000000000:ℚ) (19473221247375,19491892337510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663)⟩,⟨powerIntervalFromScaled (488546822168450849/500000000000000000:ℚ) (9667624218513,9668093472405), powerIntervalFromScaled (1091714175280071391/1000000000000000000:ℚ) (11363452375947,11365541153854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052)⟩,⟨powerIntervalFromScaled (727953145622600849/500000000000000000:ℚ) (17283176697883,17296780254197), powerIntervalFromScaled (1584198773518971391/1000000000000000000:ℚ) (19545508166771,19564352806179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (37371417237323,37598099790137), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (740880861866037231/500000000000000000:ℚ) (17732067011806,17746678221761), powerIntervalFromScaled (1615989280838088829/1000000000000000000:ℚ) (20119438765603,20139674880926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (499156840050537231/500000000000000000:ℚ) (9975410905546,9975446170018), powerIntervalFromScaled (1114671917934688829/1000000000000000000:ℚ) (11713195661135,11715859417331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (742871915406337231/500000000000000000:ℚ) (17801522529202,17816291124179), powerIntervalFromScaled (1615989280838088829/1000000000000000000:ℚ) (20119438765603,20139674880926)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T13Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T13Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (461763727/1070728000:ℚ) (1585192592513,1598580929523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1585192592513,1598580929523), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2514396308795,2530296856662)⟩,⟨powerIntervalFromScaled (136172931408160057/500000000000000000:ℚ) (1499691310652,1503782638507), powerIntervalFromScaled (566298849558697333/1000000000000000000:ℚ) (4362785699232,4367985111448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807), powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315)⟩,⟨powerIntervalFromScaled (188067736675510057/500000000000000000:ℚ) (2401862259462,2406786564629), powerIntervalFromScaled (644172470841397333/1000000000000000000:ℚ) (5264879956737,5269732082558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655)⟩,⟨powerIntervalFromScaled (179455661708510057/500000000000000000:ℚ) (2243121665591,2247941216763), powerIntervalFromScaled (635976461257797333/1000000000000000000:ℚ) (5167451178461,5172352240228)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2514396308795,2530296856662), powerIntervalFromScaled (499341369/856582400:ℚ) (3067087724042,3083684328928)⟩,⟨powerIntervalFromScaled (207275853319308537/500000000000000000:ℚ) (2767936331028,2773046247623), powerIntervalFromScaled (55639174637383311/100000000000000000:ℚ) (4251897879635,4257122514576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1899892653606,1914355269366)⟩,⟨powerIntervalFromScaled (265742306297408537/500000000000000000:ℚ) (3977122757896,3982391763620), powerIntervalFromScaled (65988785890133311/100000000000000000:ℚ) (5453285994987,5458036190525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605)⟩,⟨powerIntervalFromScaled (254231362235458537/500000000000000000:ℚ) (3728340747408,3733626450193), powerIntervalFromScaled (64273064823183311/100000000000000000:ℚ) (5247699066121,5252560010753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3067087724042,3083684328928), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (436311595740995661/1000000000000000000:ℚ) (2982400126314,2987585808589), powerIntervalFromScaled (573846351128202759/1000000000000000000:ℚ) (4447863138995,4453040450721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1899892653606,1914355269366), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (566618410411195661/1000000000000000000:ℚ) (4366377387190,4371575914224), powerIntervalFromScaled (690565858171802759/1000000000000000000:ℚ) (5827012848970,5831533507766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627)⟩,⟨powerIntervalFromScaled (536896176029795661/1000000000000000000:ℚ) (4036331094651,4041592780840), powerIntervalFromScaled (667606996733502759/1000000000000000000:ℚ) (5546587520809,5551283759812)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4009162317155,4025929636012)⟩,⟨powerIntervalFromScaled (59530400115861771/125000000000000000:ℚ) (3388783541321,3394053207349), powerIntervalFromScaled (136284589200539257/250000000000000000:ℚ) (4127036151843,4132284212522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404)⟩,⟨powerIntervalFromScaled (76664758710961771/125000000000000000:ℚ) (4901103873356,4906125107641), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718)⟩,⟨powerIntervalFromScaled (72487655957036771/125000000000000000:ℚ) (4516487908796,4521645689620), powerIntervalFromScaled (161413691528389257/250000000000000000:ℚ) (5282561522271,5287404488275)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4009162317155,4025929636012), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4353805912764,4370368572967)⟩,⟨powerIntervalFromScaled (237230048149849461/500000000000000000:ℚ) (3370291317753,3375558749751), powerIntervalFromScaled (271150625339515701/500000000000000000:ℚ) (4095742334746,4100995422923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444)⟩,⟨powerIntervalFromScaled (309177277625999461/500000000000000000:ℚ) (4959923513857,4964919958375), powerIntervalFromScaled (339654802658565701/500000000000000000:ℚ) (5688982735342,5693592297499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216)⟩,⟨powerIntervalFromScaled (290505289837399461/500000000000000000:ℚ) (4529096583033,4534250611926), powerIntervalFromScaled (322966913053115701/500000000000000000:ℚ) (5285892375175,5290733606137)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4353805912764,4370368572967), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4531932115438,4548339541642)⟩,⟨powerIntervalFromScaled (97370442529087449/200000000000000000:ℚ) (3499462504127,3504742538984), powerIntervalFromScaled (521959372698674511/1000000000000000000:ℚ) (3873577515499,3878856268378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3058519645107,3075109167072)⟩,⟨powerIntervalFromScaled (126835050020487449/200000000000000000:ℚ) (5146116394637,5151027822155), powerIntervalFromScaled (665842994977174511/1000000000000000000:ℚ) (5525222110835,5529930905726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3452257016383,3469063416880)⟩,⟨powerIntervalFromScaled (118955965024327449/200000000000000000:ℚ) (4686513925623,4691616915173), powerIntervalFromScaled (628527826407974511/1000000000000000000:ℚ) (5079404704655,5084347723315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4531932115438,4548339541642), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4713945991409,4730161804944)⟩,⟨powerIntervalFromScaled (482847221396645551/1000000000000000000:ℚ) (3457548902046,3462825610399), powerIntervalFromScaled (32353766304673651/62500000000000000:ℚ) (3827125721590,3832407562078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3058519645107,3075109167072), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819)⟩,⟨powerIntervalFromScaled (633611086109145551/1000000000000000000:ℚ) (5139439759073,5144354404456), powerIntervalFromScaled (41562594244242401/62500000000000000:ℚ) (5515039244399,5519753981801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3452257016383,3469063416880), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313)⟩,⟨powerIntervalFromScaled (592105288259745551/1000000000000000000:ℚ) (4655805016278,4660918566579), powerIntervalFromScaled (39101735673767401/62500000000000000:ℚ) (5045253578031,5050212283242)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4713945991409,4730161804944), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4899860845306,4915847848194)⟩,⟨powerIntervalFromScaled (119462385781221751/250000000000000000:ℚ) (3405469815540,3410741373023), powerIntervalFromScaled (512367760540356399/1000000000000000000:ℚ) (3770183035871,3775467555818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897)⟩,⟨powerIntervalFromScaled (158016571963646751/250000000000000000:ℚ) (5121171701181,5126095087347), powerIntervalFromScaled (663179672036156399/1000000000000000000:ℚ) (5493013391035,5497740889902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3793606582533,3810433843787)⟩,⟨powerIntervalFromScaled (147097735891396751/250000000000000000:ℚ) (4613262550620,4618390250413), powerIntervalFromScaled (621687752354856399/1000000000000000000:ℚ) (4998972082514,5003951516167)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4899860845306,4915847848194), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5089689791066,5105409975575)⟩,⟨powerIntervalFromScaled (235931026532395613/500000000000000000:ℚ) (3343404560328,3348668483996), powerIntervalFromScaled (3953789304799351/7812500000000000:ℚ) (3702935903708,3708221996164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930)⟩,⟨powerIntervalFromScaled (314771770714645613/500000000000000000:ℚ) (5091382908571,5096320347133), powerIntervalFromScaled (10318444383845577/15625000000000000:ℚ) (5459224967882,5463971796753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3793606582533,3810433843787), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031)⟩,⟨powerIntervalFromScaled (291819615859595613/500000000000000000:ℚ) (4559017942895,4564162866753), powerIntervalFromScaled (19272201790363029/31250000000000000:ℚ) (4940698322062,4945702979833)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5089689791066,5105409975575), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5283445757934,5298860315858)⟩,⟨powerIntervalFromScaled (92977555129638207/200000000000000000:ℚ) (3271564778036,3276817797496), powerIntervalFromScaled (124703849666105681/250000000000000000:ℚ) (3625602193373,3630887924249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332)⟩,⟨powerIntervalFromScaled (125209137720158207/200000000000000000:ℚ) (5050170519324,5055126986441), powerIntervalFromScaled (164151735227405681/250000000000000000:ℚ) (5413780440521,5418552794122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031), powerIntervalFromScaled (137623675727/205579776000:ℚ) (4152512555916,4169210536507)⟩,⟨powerIntervalFromScaled (115570550716658207/200000000000000000:ℚ) (4493233788620,4498398356480), powerIntervalFromScaled (152674687727455681/250000000000000000:ℚ) (4870600969236,4875634660892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5283445757934,5298860315858), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5481141496183,5496210827861)⟩,⟨powerIntervalFromScaled (456929893714319711/1000000000000000000:ℚ) (3190195259249,3195433188820), powerIntervalFromScaled (490562367674857037/1000000000000000000:ℚ) (3538431953322,3543714434111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141)⟩,⟨powerIntervalFromScaled (621575735686319711/1000000000000000000:ℚ) (4997658238733,5002638251876), powerIntervalFromScaled (651862485074157037/1000000000000000000:ℚ) (5356812447535,5361616024377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137623675727/205579776000:ℚ) (4152512555916,4169210536507), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041)⟩,⟨powerIntervalFromScaled (571034278896319711/1000000000000000000:ℚ) (4416104340801,4421290178160), powerIntervalFromScaled (603655687876657037/1000000000000000000:ℚ) (4788879715055,4793945425508)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5481141496183,5496210827861), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5888402425433,5902659383473)⟩,⟨powerIntervalFromScaled (427473151132133409/1000000000000000000:ℚ) (2894682744508,2899840209614), powerIntervalFromScaled (491285899188216351/1000000000000000000:ℚ) (3546047332745,3551330219317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141), powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902)⟩,⟨powerIntervalFromScaled (599128687189233409/1000000000000000000:ℚ) (4736582668562,4741667821007), powerIntervalFromScaled (656106848452916351/1000000000000000000:ℚ) (5407766761870,5412542452244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992)⟩,⟨powerIntervalFromScaled (543709571780233409/1000000000000000000:ℚ) (4111267020339,4116517657147), powerIntervalFromScaled (605540790809816351/1000000000000000000:ℚ) (4810710085256,4815767436998)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5888402425433,5902659383473), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6311571202121,6324848105447)⟩,⟨powerIntervalFromScaled (202941148647120491/500000000000000000:ℚ) (2683904958393,2688978777271), powerIntervalFromScaled (468752282778827123/1000000000000000000:ℚ) (3311311209120,3316570538332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079)⟩,⟨powerIntervalFromScaled (292295783565520491/500000000000000000:ℚ) (4569873443095,4575014993853), powerIntervalFromScaled (640650953093927123/1000000000000000000:ℚ) (5222948359565,5227821866546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992), powerIntervalFromScaled (75768131761/102789888000:ℚ) (5127483214507,5143146385135)⟩,⟨powerIntervalFromScaled (262026234662720491/500000000000000000:ℚ) (3896257064911,3901534019122), powerIntervalFromScaled (585183425490127123/1000000000000000000:ℚ) (4576624019479,4581763453976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6311571202121,6324848105447), powerIntervalFromScaled (536919011/642436800:ℚ) (6750743909362,6762867046268)⟩,⟨powerIntervalFromScaled (23775685162570377/62500000000000000:ℚ) (2441791285098,2446739526396), powerIntervalFromScaled (442372918125985881/1000000000000000000:ℚ) (3043029810935,3048232824074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (35388549083170377/62500000000000000:ℚ) (4361863492516,4367063131327), powerIntervalFromScaled (621396254123785881/1000000000000000000:ℚ) (4995553325470,5000534265984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75768131761/102789888000:ℚ) (5127483214507,5143146385135), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803)⟩,⟨powerIntervalFromScaled (31269601784226627/62500000000000000:ℚ) (3641498209633,3646784206588), powerIntervalFromScaled (560781716887385881/1000000000000000000:ℚ) (4300922977910,4306136967191)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6750743909362,6762867046268), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226307804532012769/500000000000000000:ℚ) (3146351883240,3151580451129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (319404634979762769/500000000000000000:ℚ) (5201061008528,5205945484323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (286400154412912769/500000000000000000:ℚ) (4436041056255,4441221579773)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (593439889017/1250000000000:ℚ) (3373315494098,3378583301389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3557471405557/10000000000000:ℚ) (2214333272810,2219132129405)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136), powerIntervalFromScaled (574496653/428291200:ℚ) (18969479158864,19025272689412)⟩,⟨powerIntervalFromScaled (67677842837178207/200000000000000000:ℚ) (2058507845377,2063185166903), powerIntervalFromScaled (720677307279285881/1000000000000000000:ℚ) (6201323037472,6205579302372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15616164242106,15648125617994)⟩,⟨powerIntervalFromScaled (6797698783258207/200000000000000000:ℚ) (72049499276,72561662917), powerIntervalFromScaled (382962600137485881/1000000000000000000:ℚ) (2465719590323,2470681725309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557), powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964)⟩,⟨powerIntervalFromScaled (44032413747438207/200000000000000000:ℚ) (1099634178873,1103125480638), powerIntervalFromScaled (611288145234485881/1000000000000000000:ℚ) (4877459454372,4882490368860)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18969479158864,19025272689412), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20562999904365,20631112630006)⟩,⟨powerIntervalFromScaled (116650816539207449/200000000000000000:ℚ) (4554630004659,4559776281445), powerIntervalFromScaled (6279706082386851/7812500000000000:ℚ) (7271764165494,7275091487303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15616164242106,15648125617994), powerIntervalFromScaled (5471091013/4282912000:ℚ) (17053355220677,17095160649288)⟩,⟨powerIntervalFromScaled (49584518204047449/200000000000000000:ℚ) (1307613668418,1311439052488), powerIntervalFromScaled (7034487194901827/15625000000000000:ℚ) (3121959664895,3127182645312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19539962849563,19600098153253)⟩,⟨powerIntervalFromScaled (94933841946267449/200000000000000000:ℚ) (3372458344143,3377726045460), powerIntervalFromScaled (21896904089694279/31250000000000000:ℚ) (5952181041915,5956617021787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20562999904365,20631112630006), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (84969519370574271/125000000000000000:ℚ) (5694438714510,5699044853012), powerIntervalFromScaled (459313537633165701/500000000000000000:ℚ) (8835489939028,8837060839210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (17053355220677,17095160649288), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (41098960824474271/125000000000000000:ℚ) (1973898775059,1978503082304), powerIntervalFromScaled (274518293785915701/500000000000000000:ℚ) (4170156325224,4175396900856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19539962849563,19600098153253), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388)⟩,⟨powerIntervalFromScaled (72181556185549271/125000000000000000:ℚ) (4488694022548,4493859895273), powerIntervalFromScaled (411408458716665701/500000000000000000:ℚ) (7524046569779,7527120699572)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (443741869/302323200:ℚ) (23084287403507,23173042707969)⟩,⟨powerIntervalFromScaled (810926452060604321/1000000000000000000:ℚ) (7365968318008,7369202541928), powerIntervalFromScaled (942479394329302759/1000000000000000000:ℚ) (9172125038416,9173263242968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19338151174685,19396741635169)⟩,⟨powerIntervalFromScaled (444221964956104321/1000000000000000000:ℚ) (3061601527546,3066809500617), powerIntervalFromScaled (564849287049302759/1000000000000000000:ℚ) (4346505091470,4351708462807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22174050555163,22255198819584)⟩,⟨powerIntervalFromScaled (715893108651304321/1000000000000000000:ℚ) (6141363153123,6145664003811), powerIntervalFromScaled (850695005490802759/1000000000000000000:ℚ) (7898780910390,7901456671602)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (23084287403507,23173042707969), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23959875681933,24056105249583)⟩,⟨powerIntervalFromScaled (859034461243195661/1000000000000000000:ℚ) (8011986581392,8014536924872), powerIntervalFromScaled (995696218441933969/1000000000000000000:ℚ) (9937282085820,9937371860826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19338151174685,19396741635169), powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405)⟩,⟨powerIntervalFromScaled (484420838360995661/1000000000000000000:ℚ) (3473998396948,3479276497326), powerIntervalFromScaled (609999053424133969/1000000000000000000:ℚ) (4862462882859,4867499851841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22174050555163,22255198819584), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298)⟩,⟨powerIntervalFromScaled (768010776408795661/1000000000000000000:ℚ) (6804300934604,6808063873121), powerIntervalFromScaled (908192969413433969/1000000000000000000:ℚ) (8689480122661,8691233018320)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23959875681933,24056105249583), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24404292934830,24504373158661)⟩,⟨powerIntervalFromScaled (463396253490772957/500000000000000000:ℚ) (8950285278230,8951710657841), powerIntervalFromScaled (100288869311943311/100000000000000000:ℚ) (10042105047015,10042165720700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20539041393122,20606964557863)⟩,⟨powerIntervalFromScaled (272122089157322957/500000000000000000:ℚ) (4117165111866,4122414795278), powerIntervalFromScaled (61314783303963311/100000000000000000:ℚ) (4899119587749,4904141640719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298), powerIntervalFromScaled (304574729267/205579776000:ℚ) (23558920289105,23651708484794)⟩,⟨powerIntervalFromScaled (420014977698772957/500000000000000000:ℚ) (7754746492164,7757578456883), powerIntervalFromScaled (91762222573273311/100000000000000000:ℚ) (8821395296569,8822983916981)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24404292934830,24504373158661), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24853134557636,24957141781125)⟩,⟨powerIntervalFromScaled (950791755699956299/1000000000000000000:ℚ) (9290366389652,9291348373350), powerIntervalFromScaled (1028385327929965133/1000000000000000000:ℚ) (10416132561458,10416743250921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20539041393122,20606964557863), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20948052214729,21019229096055)⟩,⟨powerIntervalFromScaled (564266601529156299/1000000000000000000:ℚ) (4339966116506,4345171053369), powerIntervalFromScaled (634594059422965133/1000000000000000000:ℚ) (5151074583317,5155983613145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304574729267/205579776000:ℚ) (23558920289105,23651708484794), powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202)⟩,⟨powerIntervalFromScaled (866254491127456299/1000000000000000000:ℚ) (8110404544760,8112843987956), powerIntervalFromScaled (945420018537665133/1000000000000000000:ℚ) (9213900259831,9214983519097)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24853134557636,24957141781125), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25306407213227,25414418271667)⟩,⟨powerIntervalFromScaled (194917731784004699/200000000000000000:ℚ) (9631491233635,9632010523152), powerIntervalFromScaled (105368620132735211/100000000000000000:ℚ) (10791498284695,10792680407153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20948052214729,21019229096055), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21361431967447,21435934839957)⟩,⟨powerIntervalFromScaled (116816084925864699/200000000000000000:ℚ) (4564046012215,4569189378322), powerIntervalFromScaled (65583785815635211/100000000000000000:ℚ) (5404532987022,5409310467734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24507442916398,24608422263503)⟩,⟨powerIntervalFromScaled (178468009504004699/200000000000000000:ℚ) (8469112461608,8471133354650), powerIntervalFromScaled (97308660051095211/100000000000000000:ℚ) (9609845314161,9610394485095)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25306407213227,25414418271667), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25764117519149,25876209736893)⟩,⟨powerIntervalFromScaled (499090430427058537/500000000000000000:ℚ) (9973475008938,9973513046090), powerIntervalFromScaled (539394369651817029/500000000000000000:ℚ) (11168011658200,11169785854308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21361431967447,21435934839957), powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128)⟩,⟨powerIntervalFromScaled (301841668138058537/500000000000000000:ℚ) (4789199670729,4794265259702), powerIntervalFromScaled (338438350813567029/500000000000000000:ℚ) (5659286234197,5663914299218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24507442916398,24608422263503), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674)⟩,⟨powerIntervalFromScaled (459142215585608537/500000000000000000:ℚ) (8830683005510,8832259952747), powerIntervalFromScaled (500309785090867029/500000000000000000:ℚ) (10009026065856,10009039051025)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25764117519149,25876209736893), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26226272048294,26342523236038)⟩,⟨powerIntervalFromScaled (1021566064081561121/1000000000000000000:ℚ) (10315676556237,10316137593725), powerIntervalFromScaled (1103690432413797333/1000000000000000000:ℚ) (11545486686500,11547872823831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22201326435076,22282700172599)⟩,⟨powerIntervalFromScaled (623073082801661121/1000000000000000000:ℚ) (5015229599699,5020201821757), powerIntervalFromScaled (697708126069897333/1000000000000000000:ℚ) (5915132896413,5919594337274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25476263658002,25585784801736)⟩,⟨powerIntervalFromScaled (944085505447761121/1000000000000000000:ℚ) (9194934444602,9196042682588), powerIntervalFromScaled (1028016588983597333/1000000000000000000:ℚ) (10410692790069,10411295339907)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26226272048294,26342523236038), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26459017938557,26577377941562)⟩,⟨powerIntervalFromScaled (528171829333296769/500000000000000000:ℚ) (10831165636599,10832409256272), powerIntervalFromScaled (552395024324937959/500000000000000000:ℚ) (11562245815267,11564659538036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22201326435076,22282700172599), powerIntervalFromScaled (49615595537/34263296000:ℚ) (22414041595396,22497179022510)⟩,⟨powerIntervalFromScaled (326924548672396769/500000000000000000:ℚ) (5380643185307,5385433806158), powerIntervalFromScaled (348385078372337959/500000000000000000:ℚ) (5903536687673,5908006029598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25476263658002,25585784801736), powerIntervalFromScaled (126838423313/82231910400:ℚ) (25721648071744,25833360017750)⟩,⟨powerIntervalFromScaled (490671409818696769/500000000000000000:ℚ) (9729013347346,9729397148236), powerIntervalFromScaled (515194128134337959/500000000000000000:ℚ) (10445696045329,10446351042626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26459017938557,26577377941562), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26692877329565,26813365781668)⟩,⟨powerIntervalFromScaled (1068016615807859881/1000000000000000000:ℚ) (11005944758984,11007461824419), powerIntervalFromScaled (1116948864638632663/1000000000000000000:ℚ) (11748063914397,11750785826087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49615595537/34263296000:ℚ) (22414041595396,22497179022510), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741)⟩,⟨powerIntervalFromScaled (663518981491759881/1000000000000000000:ℚ) (5497113515089,5501838647989), powerIntervalFromScaled (706889760445932663/1000000000000000000:ℚ) (6029023293619,6033405411812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126838423313/82231910400:ℚ) (25721648071744,25833360017750), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786)⟩,⟨powerIntervalFromScaled (994279629126559881/1000000000000000000:ℚ) (9916665650571,9916784812356), powerIntervalFromScaled (1043835410150432663/1000000000000000000:ℚ) (10644856213671,10645812822669)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26692877329565,26813365781668), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26927851030661,27050487625749)⟩,⟨powerIntervalFromScaled (215927359206281453/200000000000000000:ℚ) (11180802197456,11182596831527), powerIntervalFromScaled (1129055879138860869/1000000000000000000:ℚ) (11934010403465,11937044954947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22842767830172,22929488248842)⟩,⟨powerIntervalFromScaled (134626914747861453/200000000000000000:ℚ) (5613704614217,5618360644119), powerIntervalFromScaled (716955941448160869/1000000000000000000:ℚ) (6154667696933,6158958726673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786), powerIntervalFromScaled (639757151683/411159552000:ℚ) (26216239040206,26332399537313)⟩,⟨powerIntervalFromScaled (201435936570481453/200000000000000000:ℚ) (10104751974654,10104903393234), powerIntervalFromScaled (1057247070295260869/1000000000000000000:ℚ) (10844661074778,10845925664480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26927851030661,27050487625749), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27163939848524,27288744340362)⟩,⟨powerIntervalFromScaled (1091203930268473317/1000000000000000000:ℚ) (11355717019453,11357793253943), powerIntervalFromScaled (570555401228995807/500000000000000000:ℚ) (12120063687578,12123415235436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22842767830172,22929488248842), powerIntervalFromScaled (25132623737/17131648000:ℚ) (23058780624267,23147320471118)⟩,⟨powerIntervalFromScaled (682695610219573317/1000000000000000000:ℚ) (5730394223609,5734977612562), powerIntervalFromScaled (363484207766795807/500000000000000000:ℚ) (6280447102322,6284643259223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (639757151683/411159552000:ℚ) (26216239040206,26332399537313), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26465447599560,26583865993989)⟩,⟨powerIntervalFromScaled (1020042731222973317/1000000000000000000:ℚ) (10293277758074,10293705619078), powerIntervalFromScaled (535311483910345807/500000000000000000:ℚ) (11045089259553,11046668117593)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27163939848524,27288744340362), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27401144587179,27528136789255)⟩,⟨powerIntervalFromScaled (137839719068051483/125000000000000000:ℚ) (11530668534132,11533030310048), powerIntervalFromScaled (576556674117273523/500000000000000000:ℚ) (12306202411149,12309875217964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (23058780624267,23147320471118), powerIntervalFromScaled (151445394359/102789888000:ℚ) (23275894344177,23366272324647)⟩,⟨powerIntervalFromScaled (86525228764838983/125000000000000000:ℚ) (5847160441691,5851667728603), powerIntervalFromScaled (368463450886873523/500000000000000000:ℚ) (6406339062751,6410436642549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26465447599560,26583865993989), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26715932872795,26836631677696)⟩,⟨powerIntervalFromScaled (129108565956001483/125000000000000000:ℚ) (10482341554516,10483051640944), powerIntervalFromScaled (541981418539323523/500000000000000000:ℚ) (11246119663124,11248018995860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27401144587179,27528136789255), powerIntervalFromScaled (819326371/513949440:ℚ) (27639466048024,27768665833382)⟩,⟨powerIntervalFromScaled (1114177999908874001/1000000000000000000:ℚ) (11705636286990,11708287454886), powerIntervalFromScaled (582531616681422347/500000000000000000:ℚ) (12492405452658,12496403687295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (23275894344177,23366272324647), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312)⟩,⟨powerIntervalFromScaled (701652975608674001/1000000000000000000:ℚ) (5963981713011,5968409513400), powerIntervalFromScaled (373415561227922347/500000000000000000:ℚ) (6532321468665,6536316846989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26715932872795,26836631677696), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562)⟩,⟨powerIntervalFromScaled (1045656828470474001/1000000000000000000:ℚ) (10671923017191,10672921033105), powerIntervalFromScaled (548633207790422347/500000000000000000:ℚ) (11447731437455,11449957370070)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27639466048024,27768665833382), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27878905029843,28010332330927)⟩,⟨powerIntervalFromScaled (281396103092514327/250000000000000000:ℚ) (11880600054716,11883544375017), powerIntervalFromScaled (294240044480355251/250000000000000000:ℚ) (12678651919650,12682979657550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23713427967371,23807538581821)⟩,⟨powerIntervalFromScaled (177762197945189327/250000000000000000:ℚ) (6080836817471,6085181823203), powerIntervalFromScaled (189170200752705251/250000000000000000:ℚ) (6658372537778,6662262169910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562), powerIntervalFromScaled (650887221919/411159552000:ℚ) (27220737531110,27346064990998)⟩,⟨powerIntervalFromScaled (264601848225389327/250000000000000000:ℚ) (10862002053319,10863293623986), powerIntervalFromScaled (277633360982130251/250000000000000000:ℚ) (11649903984319,11652462560925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27878905029843,28010332330927), powerIntervalFromScaled (27527429679/17131648000:ℚ) (28119462328830,28253137137323)⟩,⟨powerIntervalFromScaled (1136936732829584909/1000000000000000000:ℚ) (12055539840239,12058780983576), powerIntervalFromScaled (594401952551774281/500000000000000000:ℚ) (12864921143918,12869582367400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23713427967371,23807538581821), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732)⟩,⟨powerIntervalFromScaled (720389026582384909/1000000000000000000:ℚ) (6197704860144,6201963839162), powerIntervalFromScaled (383237835972224281/500000000000000000:ℚ) (6784470805401,6788251226023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (27220737531110,27346064990998), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721)⟩,⟨powerIntervalFromScaled (1071119982956284909/1000000000000000000:ℚ) (11052558817153,11054149489187), powerIntervalFromScaled (561881832871674281/500000000000000000:ℚ) (11852616948563,11855514132314)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (28119462328830,28253137137323), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28361138738602,28497081105270)⟩,⟨powerIntervalFromScaled (574117353510539109/500000000000000000:ℚ) (12230435867991,12233977415536), powerIntervalFromScaled (300148535287336213/250000000000000000:ℚ) (13051192676874,13056191275443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732), powerIntervalFromScaled (154044002107/102789888000:ℚ) (24155375481835,24253294301481)⟩,⟨powerIntervalFromScaled (364836715377239109/500000000000000000:ℚ) (6314565261613,6318735057650), powerIntervalFromScaled (194053865192611213/250000000000000000:ℚ) (6910595115274,6914262938204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27730660920644,27860707969785)⟩,⟨powerIntervalFromScaled (541897181696489109/500000000000000000:ℚ) (11243573703330,11245468944843), powerIntervalFromScaled (284239206900211213/250000000000000000:ℚ) (12055850211680,12059091884894)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28361138738602,28497081105270), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28603935050223,28742165084757)⟩,⟨powerIntervalFromScaled (289869520862104767/250000000000000000:ℚ) (12405268579321,12409114023130), powerIntervalFromScaled (606165307640268197/500000000000000000:ℚ) (13237446285101,13242786055757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (24155375481835,24253294301481), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402)⟩,⟨powerIntervalFromScaled (184725439442929767/250000000000000000:ℚ) (6431397748826,6435475281107), powerIntervalFromScaled (392949951972518197/500000000000000000:ℚ) (7036724610851,7040276528766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27730660920644,27860707969785), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611)⟩,⟨powerIntervalFromScaled (274107575413154767/250000000000000000:ℚ) (11435027340492,11437232541251), powerIntervalFromScaled (575056339482968197/500000000000000000:ℚ) (12259583885657,12263175849940)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28603935050223,28742165084757), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28847852052219,28988389923079)⟩,⟨powerIntervalFromScaled (1170666613328833217/1000000000000000000:ℚ) (12580018628133,12584171371496), powerIntervalFromScaled (1224013059637542107/1000000000000000000:ℚ) (13423661946084,13429346593641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24601743622505,24703546714750)⟩,⟨powerIntervalFromScaled (748073763784733217/1000000000000000000:ℚ) (6548182346410,6552164609350), powerIntervalFromScaled (795528738804642107/1000000000000000000:ℚ) (7162838727030,7166271511183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611), powerIntervalFromScaled (132403458431/82231910400:ℚ) (28245710891658,28380569048010)⟩,⟨powerIntervalFromScaled (1109027567802433217/1000000000000000000:ℚ) (11626900585216,11629421056810), powerIntervalFromScaled (1163230972130642107/1000000000000000000:ℚ) (12463798307091,12467746283470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28847852052219,28988389923079), powerIntervalFromScaled (83881592911/51394944000:ℚ) (29092890530595,29235756464856)⟩,⟨powerIntervalFromScaled (590900025267536927/500000000000000000:ℚ) (12754666876652,12759130234440), powerIntervalFromScaled (1235641209217997131/1000000000000000000:ℚ) (13609819844091,13615852981499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24601743622505,24703546714750), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730)⟩,⟨powerIntervalFromScaled (378594603781836927/500000000000000000:ℚ) (6664899368430,6668783431314), powerIntervalFromScaled (805101705505397131/1000000000000000000:ℚ) (7288917182304,7292227682230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (28245710891658,28380569048010), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215)⟩,⟨powerIntervalFromScaled (560792967239486927/500000000000000000:ℚ) (11819174516176,11822015492177), powerIntervalFromScaled (1176311462153897131/1000000000000000000:ℚ) (12668474031553,12672783660619)⟩⟩])

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (189/256:ℚ) (5145242249169,5160878189928)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (29092890530595,29235756464856), powerIntervalFromScaled (112058674527/68526592000:ℚ) (29215830568368,29359868137758)⟩,⟨powerIntervalFromScaled (149951497557438671/125000000000000000:ℚ) (13035643694762,13040613983741), powerIntervalFromScaled (1234775060387906491/1000000000000000000:ℚ) (13595925771439,13601932771669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730), powerIntervalFromScaled (312635567773/205579776000:ℚ) (24939424789240,25044191302065)⟩,⟨powerIntervalFromScaled (96622709920276171/125000000000000000:ℚ) (6868638643895,6872344293093), powerIntervalFromScaled (803207376818606491/1000000000000000000:ℚ) (7263913515759,7267248517311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215), powerIntervalFromScaled (1332382136987/822319104000:ℚ) (28635367380744,28773894275408)⟩,⟨powerIntervalFromScaled (142604875719176171/125000000000000000:ℚ) (12115858898442,12119203236530), powerIntervalFromScaled (1176177674152906491/1000000000000000000:ℚ) (12666375311888,12670681208307)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5145242249169,5160878189928), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (29215830568368,29359868137758), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29339051268856,29484265552054)⟩,⟨powerIntervalFromScaled (301293038829537467/250000000000000000:ℚ) (13123745671679,13128876717690), powerIntervalFromScaled (1240512732008861039/1000000000000000000:ℚ) (13688047760028,13694228438642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312635567773/205579776000:ℚ) (24939424789240,25044191302065), powerIntervalFromScaled (10442840657/6852659200:ℚ) (25052539077895,25158303003512)⟩,⟨powerIntervalFromScaled (194382894351337467/250000000000000000:ℚ) (6927693968037,6931346270389), powerIntervalFromScaled (807916477154661039/1000000000000000000:ℚ) (7326119838960,7329393655607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332382136987/822319104000:ℚ) (28635367380744,28773894275408), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28765895240030,28905656601907)⟩,⟨powerIntervalFromScaled (286781459138937467/250000000000000000:ℚ) (12213235296875,12216747139871), powerIntervalFromScaled (1182651836994161039/1000000000000000000:ℚ) (12768059753225,12772547073258)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (191/256:ℚ) (5265232462356,5280677147726)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29339051268856,29484265552054), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29462552729609,29608948812579)⟩,⟨powerIntervalFromScaled (605359222806843353/500000000000000000:ℚ) (13211812747599,13217105338500), powerIntervalFromScaled (1246236656829728603/1000000000000000000:ℚ) (13780143102116,13786498301715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (25052539077895,25158303003512), powerIntervalFromScaled (313934871647/205579776000:ℚ) (25165930489114,25272696643248)⟩,⟨powerIntervalFromScaled (391033613258793353/500000000000000000:ℚ) (6986722338483,6990320596612), powerIntervalFromScaled (812611439896628603/1000000000000000000:ℚ) (7388305203701,7391517098736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28765895240030,28905656601907), powerIntervalFromScaled (267589434421/164463820800:ℚ) (28896744482054,29037746103370)⟩,⟨powerIntervalFromScaled (576701421365543353/500000000000000000:ℚ) (12310702942858,12314383567656), powerIntervalFromScaled (1189116385908828603/1000000000000000000:ℚ) (12869847126590,12874517222245)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5265232462356,5280677147726), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29462552729609,29608948812579), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001)⟩,⟨powerIntervalFromScaled (608125410721710057/500000000000000000:ℚ) (13299842598862,13305297511539), powerIntervalFromScaled (312986700713169059/250000000000000000:ℚ) (13872209402167,13878739954050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313934871647/205579776000:ℚ) (25165930489114,25272696643248), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262)⟩,⟨powerIntervalFromScaled (393294298696960057/500000000000000000:ℚ) (7045721392144,7049264917970), powerIntervalFromScaled (204323058419694059/250000000000000000:ℚ) (7450467181309,7453616427632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267589434421/164463820800:ℚ) (28896744482054,29037746103370), powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239)⟩,⟨powerIntervalFromScaled (579834998343960057/500000000000000000:ℚ) (12408259545780,12412110219546), powerIntervalFromScaled (298892822844119059/250000000000000000:ℚ) (12971735084532,12976589297862)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (193/256:ℚ) (5386727207001,5401965537895)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29710398321339,29859173290830)⟩,⟨powerIntervalFromScaled (244353850611863749/200000000000000000:ℚ) (13387832913911,13393450914302), powerIntervalFromScaled (1257643138244501391/1000000000000000000:ℚ) (13964244276706,13970951000887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262), powerIntervalFromScaled (105078058507/68526592000:ℚ) (25393545092478,25502330181359)⟩,⟨powerIntervalFromScaled (158219132176423749/200000000000000000:ℚ) (7104688782230,7108176896946), powerIntervalFromScaled (821958827297401391/1000000000000000000:ℚ) (7512603359261,7515689239359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239), powerIntervalFromScaled (1343512207223/822319104000:ℚ) (29159407595931,29302907148737)⟩,⟨powerIntervalFromScaled (233185454196843749/200000000000000000:ℚ) (12505902827645,12509924807826), powerIntervalFromScaled (1202016524035201391/1000000000000000000:ℚ) (13073721292115,13078760955228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5386727207001,5401965537895), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29710398321339,29859173290830), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29834742646648,29984714717408)⟩,⟨powerIntervalFromScaled (1227273710866389831/1000000000000000000:ℚ) (13475781393174,13481563236292), powerIntervalFromScaled (1263325631334504231/1000000000000000000:ℚ) (14056245354206,14063129059440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105078058507/68526592000:ℚ) (25393545092478,25502330181359), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25507768490800,25617570301157)⟩,⟨powerIntervalFromScaled (795588387980289831/1000000000000000000:ℚ) (7163622178032,7167054212085), powerIntervalFromScaled (826611189709404231/1000000000000000000:ℚ) (7574711340992,7577733146920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1343512207223/822319104000:ℚ) (29159407595931,29302907148737), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29291221708082,29435978950868)⟩,⟨powerIntervalFromScaled (1172174638325589831/1000000000000000000:ℚ) (12603630522919,12607825057256), powerIntervalFromScaled (1208452054680504231/1000000000000000000:ℚ) (13175803426778,13181029861847)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (195/256:ℚ) (5509729463842,5524746155806)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29834742646648,29984714717408), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29959368120887,30110542407919)⟩,⟨powerIntervalFromScaled (616382082710356593/500000000000000000:ℚ) (13563685748957,13569632178912), powerIntervalFromScaled (31724856265327987/25000000000000000:ℚ) (14148210274983,14155271758785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25507768490800,25617570301157), powerIntervalFromScaled (3723923287/2418585600:ℚ) (25622269424043,25733092802092)⟩,⟨powerIntervalFromScaled (400033374917956593/500000000000000000:ℚ) (7222519264738,7225894557801), powerIntervalFromScaled (20781232250760487/25000000000000000:ℚ) (7636788745697,7639745779050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29291221708082,29435978950868), powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29423357683565,29569378444424)⟩,⟨powerIntervalFromScaled (589206035782056593/500000000000000000:ℚ) (12701440378386,12705808704926), powerIntervalFromScaled (30371946356590487/25000000000000000:ℚ) (13277979178192,13283393697464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5509729463842,5524746155806), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29959368120887,30110542407919), powerIntervalFromScaled (17036179357/10278988800:ℚ) (30084274840838,30236656466383)⟩,⟨powerIntervalFromScaled (1238240587428575209/1000000000000000000:ℚ) (13651543705341,13657655455362), powerIntervalFromScaled (637324482365150751/500000000000000000:ℚ) (14240136691093,14247376739758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3723923287/2418585600:ℚ) (25622269424043,25733092802092), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414)⟩,⟨powerIntervalFromScaled (804530717744175209/1000000000000000000:ℚ) (7281377743224,7284695644183), powerIntervalFromScaled (417936548766700751/500000000000000000:ℚ) (7698833208136,7701724780038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29423357683565,29569378444424), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977)⟩,⟨powerIntervalFromScaled (1184639543696375209/1000000000000000000:ℚ) (12799330153002,12803873500109), powerIntervalFromScaled (610646946944850751/500000000000000000:ℚ) (13380246248112,13385850153920)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (197/256:ℚ) (5634242188699,5649021773178)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (30084274840838,30236656466383), powerIntervalFromScaled (341373239077/205579776000:ℚ) (30209462903137,30363056996662)⟩,⟨powerIntervalFromScaled (621851473872145059/500000000000000000:ℚ) (13739352998066,13745630790529), powerIntervalFromScaled (128028974249398169/100000000000000000:ℚ) (14332022266225,14339441654854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414), powerIntervalFromScaled (317832783269/205579776000:ℚ) (25852104305740,25964985388191)⟩,⟨powerIntervalFromScaled (404490131573345059/500000000000000000:ℚ) (7340195329878,7343455196801), powerIntervalFromScaled (84048258164688169/100000000000000000:ℚ) (7760842378458,7763667809533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977), powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29688595702882,29837161019887)⟩,⟨powerIntervalFromScaled (595428513931195059/500000000000000000:ℚ) (12897297617756,12902017204123), powerIntervalFromScaled (122770014481648169/100000000000000000:ℚ) (13482602350245,13488396935019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5634242188699,5649021773178), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (30209462903137,30363056996662), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30334932404264,30489744102455)⟩,⟨powerIntervalFromScaled (19517987771400331/15625000000000000:ℚ) (13827111374447,13833555920893), powerIntervalFromScaled (1285916552868102469/1000000000000000000:ℚ) (14423864675598,14431464168118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317832783269/205579776000:ℚ) (25852104305740,25964985388191), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308)⟩,⟨powerIntervalFromScaled (25419229925935037/31250000000000000:ℚ) (7398969756406,7402170956524), powerIntervalFromScaled (845077711953402469/1000000000000000000:ℚ) (7822813922008,7825572542361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29688595702882,29837161019887), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300)⟩,⟨powerIntervalFromScaled (37408265542003787/31250000000000000:ℚ) (12995340555533,13000237590194), powerIntervalFromScaled (1234096578452602469/1000000000000000000:ℚ) (13585045210113,13591031756388)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (199/256:ℚ) (5760268312938,5774795138514)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30334932404264,30489744102455), powerIntervalFromScaled (342672542951/205579776000:ℚ) (30460683440553,30616717887303)⟩,⟨powerIntervalFromScaled (627292683725657367/500000000000000000:ℚ) (13914816593252,13921428594414), powerIntervalFromScaled (322882341242941017/250000000000000000:ℚ) (14515661605871,14523441955057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308), powerIntervalFromScaled (106377362381/68526592000:ℚ) (26083050556736,26198008819467)⟩,⟨powerIntervalFromScaled (408917986461707367/500000000000000000:ℚ) (7457698769651,7460840679333), powerIntervalFromScaled (212414614547041017/250000000000000000:ℚ) (7884745519159,7887436668355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300), powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29955122608579,30106255901149)⟩,⟨powerIntervalFromScaled (601630962782007367/500000000000000000:ℚ) (13093456760978,13098532443324), powerIntervalFromScaled (310120791589091017/250000000000000000:ℚ) (13687572564922,13693752345349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5760268312938,5774795138514), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (30460683440553,30616717887303), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30586716108183,30743978454586)⟩,⟨powerIntervalFromScaled (630002684640317077/500000000000000000:ℚ) (14002466424621,14009246570447), powerIntervalFromScaled (648564074038447339/500000000000000000:ℚ) (14607410755030,14615372702526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106377362381/68526592000:ℚ) (26083050556736,26198008819467), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192)⟩,⟨powerIntervalFromScaled (411121040449467077/500000000000000000:ℚ) (7516380131417,7519462136151), powerIntervalFromScaled (427112395118747339/500000000000000000:ℚ) (7946634865137,7949257892178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29955122608579,30106255901149), powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154)⟩,⟨powerIntervalFromScaled (604724643041617077/500000000000000000:ℚ) (13191644040361,13196899560145), powerIntervalFromScaled (623429940116847339/500000000000000000:ℚ) (13790182163425,13796556440785)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (201/256:ℚ) (5887810743917,5902068977531)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30586716108183,30743978454586), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30713030503189,30871525907528)⟩,⟨powerIntervalFromScaled (1265411194291106661/1000000000000000000:ℚ) (14090058649953,14097007619630), powerIntervalFromScaled (1302712871607735531/1000000000000000000:ℚ) (14699109832310,14707254108654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192), powerIntervalFromScaled (320431391017/205579776000:ℚ) (26315108993459,26432163972825)⟩,⟨powerIntervalFromScaled (826633653569006661/1000000000000000000:ℚ) (7575011618302,7578033112667), powerIntervalFromScaled (858776678137435531/1000000000000000000:ℚ) (8008479669851,8011033933154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154), powerIntervalFromScaled (273154469539/164463820800:ℚ) (30222939352136,30376664110823)⟩,⟨powerIntervalFromScaled (1215626552601006661/1000000000000000000:ℚ) (13289900211452,13295336748810), powerIntervalFromScaled (1253226691937235531/1000000000000000000:ℚ) (13892871765800,13899441793013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5887810743917,5902068977531), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30713030503189,30871525907528), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30839626721453,30999360349192)⟩,⟨powerIntervalFromScaled (158850351757241471/125000000000000000:ℚ) (14177591061824,14184709523800), powerIntervalFromScaled (1308283505138423827/1000000000000000000:ℚ) (14790756558083,14799083882729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (26315108993459,26432163972825), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526)⟩,⟨powerIntervalFromScaled (103876332885616471/125000000000000000:ℚ) (7633591021516,7636551409160), powerIntervalFromScaled (863314092071823827/1000000000000000000:ℚ) (8070277657725,8072762525100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273154469539/164463820800:ℚ) (30222939352136,30376664110823), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456)⟩,⟨powerIntervalFromScaled (152724212369078971/125000000000000000:ℚ) (13388223103391,13393841828847), powerIntervalFromScaled (1259583573464823827/1000000000000000000:ℚ) (13995639143530,14002406163665)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (203/256:ℚ) (6016872365421,6030845993573)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30839626721453,30999360349192), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30966504858711,31127481882487)⟩,⟨powerIntervalFromScaled (1276180200296066363/1000000000000000000:ℚ) (14265061463882,14272350075892), powerIntervalFromScaled (1313840018392226737/1000000000000000000:ℚ) (14882348663780,14890859745118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526), powerIntervalFromScaled (321730694891/205579776000:ℚ) (26548280429614,26667451722280)⟩,⟨powerIntervalFromScaled (835373081736466363/1000000000000000000:ℚ) (7692116146729,7695014840347), powerIntervalFromScaled (867837002371526737/1000000000000000000:ℚ) (8132026567538,8134441416165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456), powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30492046881852,30648386668139)⟩,⟨powerIntervalFromScaled (1227950699108766363/1000000000000000000:ℚ) (13486610556567,13492412631053), powerIntervalFromScaled (1265930496957426737/1000000000000000000:ℚ) (14098482079264,14105447325551)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6016872365421,6030845993573), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30966504858711,31127481882487), powerIntervalFromScaled (1695690209/1007744000:ℚ) (31093665010550,31255890610161)⟩,⟨powerIntervalFromScaled (320385831214751909/250000000000000000:ℚ) (14352467670760,14359927079851), powerIntervalFromScaled (1319382381239939251/1000000000000000000:ℚ) (14973883891794,14982579427176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (26548280429614,26667451722280), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890)⟩,⟨powerIntervalFromScaled (209930220487326909/250000000000000000:ℚ) (7750584813898,7753421235206), powerIntervalFromScaled (872345379512839251/1000000000000000000:ℚ) (8193724152273,8196068368679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30492046881852,30648386668139), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754)⟩,⟨powerIntervalFromScaled (308524381793276909/250000000000000000:ℚ) (13585060422483,13591046997346), powerIntervalFromScaled (1272267434699239251/1000000000000000000:ℚ) (14201398366722,14208563062565)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (205/256:ℚ) (6147456038084,6161128868016)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (31093665010550,31255890610161), powerIntervalFromScaled (346570454573/205579776000:ℚ) (31221107272409,31384586634808)⟩,⟨powerIntervalFromScaled (80430759983606481/62500000000000000:ℚ) (14439807507985,14447438350537), powerIntervalFromScaled (1324910563697990491/1000000000000000000:ℚ) (15065359995383,15074240671143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26782565676205,26903872938983)⟩,⟨powerIntervalFromScaled (52753377267806481/62500000000000000:ℚ) (7808994857118,7811768436830), powerIntervalFromScaled (876839194115490491/1000000000000000000:ℚ) (8255368178946,8257641158984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30762446142859,30921424588970)⟩,⟨powerIntervalFromScaled (77514634836393981/62500000000000000:ℚ) (13683570563656,13689742780673), powerIntervalFromScaled (1278594359114190491/1000000000000000000:ℚ) (14304385810545,14311751169533)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6147456038084,6161128868016), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (31221107272409,31384586634808), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31348831739582,31513570058865)⟩,⟨powerIntervalFromScaled (646113338529368249/500000000000000000:ℚ) (14527078811883,14534881713636), powerIntervalFromScaled (332606133981951351/250000000000000000:ℚ) (15156774738594,15165841230075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26782565676205,26903872938983), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009)⟩,⟨powerIntervalFromScaled (424186258719168249/500000000000000000:ℚ) (7867344124462,7870054302264), powerIntervalFromScaled (220329604235551351/250000000000000000:ℚ) (8316956428472,8319157577294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30762446142859,30921424588970), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250)⟩,⟨powerIntervalFromScaled (623180282051868249/500000000000000000:ℚ) (13782138853481,13788497844874), powerIntervalFromScaled (321227810691576351/250000000000000000:ℚ) (14407442226207,14415009452122)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (207/256:ℚ) (6279564599801,6292920260660)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31348831739582,31513570058865), powerIntervalFromScaled (115956586149/68526592000:ℚ) (31476838507216,31642840984615)⟩,⟨powerIntervalFromScaled (64877342454191623/50000000000000000:ℚ) (14614279429504,14622255005580), powerIntervalFromScaled (33398106705851873/25000000000000000:ℚ) (15248125896174,15257378867746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009), powerIntervalFromScaled (324329302639/205579776000:ℚ) (27017965541557,27141428491240)⟩,⟨powerIntervalFromScaled (42633814911881623/50000000000000000:ℚ) (7925630477831,7928276702361), powerIntervalFromScaled (22144575472414373/25000000000000000:ℚ) (8378486695502,8380615427540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31034138077151,31195778885852)⟩,⟨powerIntervalFromScaled (62623836091741623/50000000000000000:ℚ) (13880763176128,13887310064573), powerIntervalFromScaled (32280451458944373/25000000000000000:ℚ) (14510565439887,14518335726720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6279564599801,6292920260660), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (31476838507216,31642840984615), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31605127670310,31772399514185)⟩,⟨powerIntervalFromScaled (81428290512998183/62500000000000000:ℚ) (14701407218523,14709556073455), powerIntervalFromScaled (1341409731063541031/1000000000000000000:ℚ) (15339411253480,15348851358567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (27017965541557,27141428491240), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774)⟩,⟨powerIntervalFromScaled (53560334477629433/62500000000000000:ℚ) (7983851792807,7986433521625), powerIntervalFromScaled (890232971022441031/1000000000000000000:ℚ) (8439956788295,8442012527235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31034138077151,31195778885852), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825)⟩,⟨powerIntervalFromScaled (78661412825091933/62500000000000000:ℚ) (13979441426418,13986177325063), powerIntervalFromScaled (1297514778727541031/1000000000000000000:ℚ) (14613753288363,14621727820325)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (209/256:ℚ) (6413200866128,6426222810109)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31605127670310,31772399514185), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31733699323722,31902245749547)⟩,⟨powerIntervalFromScaled (1308144046957818179/1000000000000000000:ℚ) (14788460047154,14796782774904), powerIntervalFromScaled (673440447501589859/500000000000000000:ℚ) (15430628606395,15440256487497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774), powerIntervalFromScaled (325628606513/205579776000:ℚ) (27254480831329,27380119244533)⟩,⟨powerIntervalFromScaled (861239650740818179/1000000000000000000:ℚ) (8042005958503,8044522658070), powerIntervalFromScaled (447334122250889859/500000000000000000:ℚ) (8501364528558,8503346707317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31307123623603,31471450568015)⟩,⟨powerIntervalFromScaled (1264678188956618179/1000000000000000000:ℚ) (14078171509717,14085097522192), powerIntervalFromScaled (651900688424989859/500000000000000000:ℚ) (14717003618897,14725183570427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6413200866128,6426222810109), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31733699323722,31902245749547), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31862553562160,32032379792521)⟩,⟨powerIntervalFromScaled (164177627248982947/125000000000000000:ℚ) (14875435794085,14883932978075), powerIntervalFromScaled (84521108173731973/62500000000000000:ℚ) (15521775761256,15531592049971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (27254480831329,27380119244533), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263)⟩,⟨powerIntervalFromScaled (108187396094070447/125000000000000000:ℚ) (8100090877430,8102542023081), powerIntervalFromScaled (56193050665869473/62500000000000000:ℚ) (8562707751317,8564615812021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31307123623603,31471450568015), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061)⟩,⟨powerIntervalFromScaled (158845430997495447/125000000000000000:ℚ) (14176951341833,14184068562264), powerIntervalFromScaled (81879864114606973/62500000000000000:ℚ) (14820314289129,14828700824914)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31862553562160,32032379792521), powerIntervalFromScaled (87779504533/51394944000:ℚ) (32121110172240,32293511707812)⟩,⟨powerIntervalFromScaled (655508938194047933/500000000000000000:ℚ) (14835807064677,14844224670101), powerIntervalFromScaled (1370851205561610239/1000000000000000000:ℚ) (15832262251570,15842726099213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757)⟩,⟨powerIntervalFromScaled (431039110657047933/500000000000000000:ℚ) (8053430731460,8055934584572), powerIntervalFromScaled (915528611056110239/1000000000000000000:ℚ) (8792051701360,8793677109797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268)⟩,⟨powerIntervalFromScaled (634586349783147933/500000000000000000:ℚ) (14151108395003,14158175495225), powerIntervalFromScaled (1330243073607210239/1000000000000000000:ℚ) (15153763563189,15162823921273)⟩⟩])

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (32121110172240,32293511707812), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32380798255355,32555796071553)⟩,⟨powerIntervalFromScaled (1032354552038461/781250000000000:ℚ) (15007478385024,15016241819699), powerIntervalFromScaled (345437651828228127/250000000000000000:ℚ) (16015953471229,16026804572475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766)⟩,⟨powerIntervalFromScaled (5440234397823313/6250000000000000:ℚ) (8167596786707,8169970995702), powerIntervalFromScaled (231088207208553127/250000000000000000:ℚ) (8915937779699,8917406922603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505)⟩,⟨powerIntervalFromScaled (2001884000956297/1562500000000000:ℚ) (14346961240094,14354409866597), powerIntervalFromScaled (335702748227028127/250000000000000000:ℚ) (15362757477560,15372245567915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32380798255355,32555796071553), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32641618564023,32819233692809)⟩,⟨powerIntervalFromScaled (33293787232118559/25000000000000000:ℚ) (15178799826092,15187911206183), powerIntervalFromScaled (696296137031067961/500000000000000000:ℚ) (16199329242964,16210569961017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046)⟩,⟨powerIntervalFromScaled (21968427346148559/25000000000000000:ℚ) (8281446272972,8283688917931), powerIntervalFromScaled (466558903342917961/500000000000000000:ℚ) (9039530414553,9040841202102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607)⟩,⟨powerIntervalFromScaled (32329924534878559/25000000000000000:ℚ) (14542970446339,14550804760579), powerIntervalFromScaled (677668970320967961/500000000000000000:ℚ) (15571960801308,15581881155566)⟩⟩])

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32641618564023,32819233692809), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32903571848492,33083825378232)⟩,⟨powerIntervalFromScaled (134203065236665571/100000000000000000:ℚ) (15349754961620,15359216320603), powerIntervalFromScaled (701687988723017129/500000000000000000:ℚ) (16382372448911,16394005060456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618)⟩,⟨powerIntervalFromScaled (88697678424665571/100000000000000000:ℚ) (8394963083802,8397072314090), powerIntervalFromScaled (470911660442317129/500000000000000000:ℚ) (9162812848271,9163963263629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202)⟩,⟨powerIntervalFromScaled (130514616743045571/100000000000000000:ℚ) (14739119865717,14747343954147), powerIntervalFromScaled (683911853621517129/500000000000000000:ℚ) (15781356832976,15791713904950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32903571848492,33083825378232), powerIntervalFromScaled (89078808407/51394944000:ℚ) (33166658856753,33349571932079)⟩,⟨powerIntervalFromScaled (1352251105753390071/1000000000000000000:ℚ) (15520327523598,15530140812662), powerIntervalFromScaled (176762686399057277/125000000000000000:ℚ) (16565066129014,16577092824607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788)⟩,⟨powerIntervalFromScaled (895156369119590071/1000000000000000000:ℚ) (8508131312197,8510105346047), powerIntervalFromScaled (118808643720419777/125000000000000000:ℚ) (9285768520423,9286756619346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741)⟩,⟨powerIntervalFromScaled (1317053126104590071/1000000000000000000:ℚ) (14935393505323,14944011379617), powerIntervalFromScaled (172533510644832277/125000000000000000:ℚ) (15990929025010,16001727190891)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (33166658856753,33349571932079), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33430880334553,33616474156226)⟩,⟨powerIntervalFromScaled (681206320627318967/500000000000000000:ℚ) (15690501399954,15700668488407), powerIntervalFromScaled (1424768591082962883/1000000000000000000:ℚ) (16747393478764,16759816363215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167)⟩,⟨powerIntervalFromScaled (451637822305768967/500000000000000000:ℚ) (8620935246826,8622772370921), powerIntervalFromScaled (959055073677062883/1000000000000000000:ℚ) (9408381064148,9409204974578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741), powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515)⟩,⟨powerIntervalFromScaled (664458833320718967/500000000000000000:ℚ) (15131775524374,15140791121656), powerIntervalFromScaled (1392670868811862883/1000000000000000000:ℚ) (16200660980836,16211904539402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33430880334553,33616474156226), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33696237025416,33884532850183)⟩,⟨powerIntervalFromScaled (1372515052557593181/1000000000000000000:ℚ) (15860260632323,15870783308008), powerIntervalFromScaled (717688527458265059/500000000000000000:ℚ) (16929337847014,16942158939782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691)⟩,⟨powerIntervalFromScaled (911334408717393181/1000000000000000000:ℚ) (8733359368405,8735057937455), powerIntervalFromScaled (483790437483665059/500000000000000000:ℚ) (9530634302649,9531292224312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683)⟩,⟨powerIntervalFromScaled (1340739600069793181/1000000000000000000:ℚ) (15328250231341,15337667414416), powerIntervalFromScaled (702515927283265059/500000000000000000:ℚ) (16410536452065,16422229624886)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33696237025416,33884532850183), powerIntervalFromScaled (1440852581/822319104:ℚ) (33962729670653,34153748811111)⟩,⟨powerIntervalFromScaled (1382558135194318233/1000000000000000000:ℚ) (16029589413897,16040469383603), powerIntervalFromScaled (361481665618457311/250000000000000000:ℚ) (17110882733857,17124103969441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636)⟩,⟨powerIntervalFromScaled (919332461246918233/1000000000000000000:ℚ) (8845388346203,8846946782519), powerIntervalFromScaled (244011584481582311/250000000000000000:ℚ) (9652512245808,9653002449803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287)⟩,⟨powerIntervalFromScaled (1352518739190218233/1000000000000000000:ℚ) (15524802081158,15534624638744), powerIntervalFromScaled (354337710172857311/250000000000000000:ℚ) (16620539335754,16632686267406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33962729670653,34153748811111), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34230359009376,34424122833838)⟩,⟨powerIntervalFromScaled (1392541686509928271/1000000000000000000:ℚ) (16198472087333,16209710977210), powerIntervalFromScaled (58256687819322771/40000000000000000:ℚ) (17292011788577,17305635016912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640)⟩,⟨powerIntervalFromScaled (927269603794128271/1000000000000000000:ℚ) (8957007034714,8958423827772), powerIntervalFromScaled (39378049950530771/40000000000000000:ℚ) (9773999086958,9774319915340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279)⟩,⟨powerIntervalFromScaled (1364254898544728271/1000000000000000000:ℚ) (15721415672546,15731647319510), powerIntervalFromScaled (57185105093086771/40000000000000000:ℚ) (16830653671802,16843258430080)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34230359009376,34424122833838), powerIntervalFromScaled (181405876499/102789888000:ℚ) (34499125778516,34695655710871)⟩,⟨powerIntervalFromScaled (28049310112616743/20000000000000000:ℚ) (16366893142724,16378492498702), powerIntervalFromScaled (733424218793120263/500000000000000000:ℚ) (17472708807663,17486735794520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720)⟩,⟨powerIntervalFromScaled (18702912794104743/20000000000000000:ℚ) (9068200470420,9069474176436), powerIntervalFromScaled (496397697785570263/500000000000000000:ℚ) (9895079199763,9895229065130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543)⟩,⟨powerIntervalFromScaled (27518957887704743/20000000000000000:ℚ) (15918075745410,15928720123003), powerIntervalFromScaled (720931008226720263/500000000000000000:ℚ) (17040863640412,17053930216544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (34499125778516,34695655710871), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34769030712835,34968348232415)⟩,⟨powerIntervalFromScaled (1412329393434756541/1000000000000000000:ℚ) (16534837215644,16546798503853), powerIntervalFromScaled (369305043576655017/250000000000000000:ℚ) (17652957732883,17667390160270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292)⟩,⟨powerIntervalFromScaled (942960374049356541/1000000000000000000:ℚ) (9178953868718,9180083110203), powerIntervalFromScaled (250269642073580017/250000000000000000:ℚ) (10015714520291,10015737135230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913)⟩,⟨powerIntervalFromScaled (1387597544644256541/1000000000000000000:ℚ) (16114767178334,16125827854432), powerIntervalFromScaled (363513452964105017/250000000000000000:ℚ) (17251153559634,17264685868503)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34769030712835,34968348232415), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35312258005298,35517215358422)⟩,⟨powerIntervalFromScaled (1404772203971598077/1000000000000000000:ℚ) (16406119179753,16417802849470), powerIntervalFromScaled (1515033610219953797/1000000000000000000:ℚ) (18314997536650,18330941674879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666)⟩,⟨powerIntervalFromScaled (933352665039398077/1000000000000000000:ℚ) (9042849443961,9044155945380), powerIntervalFromScaled (1034710487644353797/1000000000000000000:ℚ) (10509582160034,10510333316801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913), powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195)⟩,⟨powerIntervalFromScaled (1381842720356498077/1000000000000000000:ℚ) (16017508711327,16028363104305), powerIntervalFromScaled (1495558172797253797/1000000000000000000:ℚ) (17973066189722,17988225170101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35312258005298,35517215358422), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35860046722019,36070730487983)⟩,⟨powerIntervalFromScaled (142384932699562663/100000000000000000:ℚ) (16731656340256,16744044915394), powerIntervalFromScaled (767855065280358497/500000000000000000:ℚ) (18680219097141,18697012031762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712)⟩,⟨powerIntervalFromScaled (94832466722112663/100000000000000000:ℚ) (9255222961327,9256251603269), powerIntervalFromScaled (525599834466808497/500000000000000000:ℚ) (10754423640478,10755548475096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639)⟩,⟨powerIntervalFromScaled (140457444948422663/100000000000000000:ℚ) (16402755157087,16414431590759), powerIntervalFromScaled (759996741063158497/500000000000000000:ℚ) (18402400452192,18418546772273)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35860046722019,36070730487983), powerIntervalFromScaled (92976720029/51394944000:ℚ) (36412402664440,36628899861296)⟩,⟨powerIntervalFromScaled (721341277212506227/500000000000000000:ℚ) (17054991278764,17068089026948), powerIntervalFromScaled (778072791885498209/500000000000000000:ℚ) (19043395673752,19061042858797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876)⟩,⟨powerIntervalFromScaled (481523679361156227/500000000000000000:ℚ) (9465565475671,9466312026003), powerIntervalFromScaled (533720997464498209/500000000000000000:ℚ) (10997320457426,10998823935669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318)⟩,⟨powerIntervalFromScaled (713564447994706227/500000000000000000:ℚ) (16787821431518,16800332552596), powerIntervalFromScaled (772127865886598209/500000000000000000:ℚ) (18831823828132,18848972135542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (36412402664440,36628899861296), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36969331600629,37191729683094)⟩,⟨powerIntervalFromScaled (365317595104779879/250000000000000000:ℚ) (17376008680810,17389819259266), powerIntervalFromScaled (1576338330555348127/1000000000000000000:ℚ) (19404404538882,19422910770523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646)⟩,⟨powerIntervalFromScaled (244379816504629879/250000000000000000:ℚ) (9673767795802,9674228523014), powerIntervalFromScaled (1083435860210548127/1000000000000000000:ℚ) (11238156635612,11240043174944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517)⟩,⟨powerIntervalFromScaled (362376171861579879/250000000000000000:ℚ) (17172593546767,17185951432716), powerIntervalFromScaled (1568343424797648127/1000000000000000000:ℚ) (19261216363527,19279380700046)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36969331600629,37191729683094), powerIntervalFromScaled (31425341301/17131648000:ℚ) (37530839265696,37759226123094)⟩,⟨powerIntervalFromScaled (739805661828900849/500000000000000000:ℚ) (17694595357407,17709121819962), powerIntervalFromScaled (1596286758423171391/1000000000000000000:ℚ) (19763125082578,19782494505796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093)⟩,⟨powerIntervalFromScaled (495869469840100849/500000000000000000:ℚ) (9879723292293,9879894958107), powerIntervalFromScaled (1099179685723071391/1000000000000000000:ℚ) (11476818710705,11479092187369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360)⟩,⟨powerIntervalFromScaled (735850237441700849/500000000000000000:ℚ) (17556959476417,17571175639511), powerIntervalFromScaled (1592255089949771391/1000000000000000000:ℚ) (19690460049865,19709653855142)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (37530839265696,37759226123094), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (748851963284687231/500000000000000000:ℚ) (18010640197174,18025885001316), powerIntervalFromScaled (1615989280838088829/1000000000000000000:ℚ) (20119438765603,20139674880926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (502852476805037231/500000000000000000:ℚ) (10083207678221,10083327826330), powerIntervalFromScaled (1114671917934688829/1000000000000000000:ℚ) (11713195661135,11715859417331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (746857466014787231/500000000000000000:ℚ) (17940809095018,17955894486440), powerIntervalFromScaled (1615989280838088829/1000000000000000000:ℚ) (20119438765603,20139674880926)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T13Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T13Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T13Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T13Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T13Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T13Pack4Fast.wy smallRowParametersB8T13Pack4Fast.wz smallRowParametersB8T13Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5856697273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4560065273129/8000000000000:ℚ)):ℝ)*|v|^p+(((10441/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6278486273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3974670273129/8000000000000:ℚ)):ℝ)*|v|^p+(((24797/200000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T12Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T13Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
