-- Prove2me | solution 1 for Hlawka310.small_row_band_6_packet_9_10_11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:22:18.650249+00:00
-- url     : https://prove2.me/submissions/1cc980d6-9f91-4cc3-b6d5-79954b6274c1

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

def smallRowParametersB6T9Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(6286658273129/8000000000000:ℚ),(3984026273129/8000000000000:ℚ),(116229/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (12240313/401523000:ℚ) (5134026995,5316396056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113013914307559511/200000000000000000:ℚ) (4338446963603,4343733535286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (747574441/6424368000:ℚ) (93937317676,95979816364)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (559686231/4282912000:ℚ) (120827523324,123311567630)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5134026995,5316396056), powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929)⟩,⟨powerIntervalFromScaled (90583788304352221/200000000000000000:ℚ) (3138851052166,3144159560208), powerIntervalFromScaled (175318369303895673/200000000000000000:ℚ) (8247356239350,8249674133210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (93937317676,95979816364), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (84019612414872221/200000000000000000:ℚ) (2811745392011,2816952747576), powerIntervalFromScaled (173542303490275673/200000000000000000:ℚ) (8125412858643,8127873043613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (120827523324,123311567630), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1196245480243,1208008488143)⟩,⟨powerIntervalFromScaled (80219841900072221/200000000000000000:ℚ) (2627677647007,2632804047631), powerIntervalFromScaled (173004499377315673/200000000000000000:ℚ) (8088601173298,8091103790417)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1055900582963,1066896923247)⟩,⟨powerIntervalFromScaled (768672602116488151/1000000000000000000:ℚ) (6805247153127,6809067975848), powerIntervalFromScaled (109001211877259323/125000000000000000:ℚ) (8184363021799,8186754750460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410)⟩,⟨powerIntervalFromScaled (733455628100188151/1000000000000000000:ℚ) (6353995779675,6358199387437), powerIntervalFromScaled (104926409048309323/125000000000000000:ℚ) (7740659141298,7743550612276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1196245480243,1208008488143), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1660329146621,1674124557468)⟩,⟨powerIntervalFromScaled (707949838694388151/1000000000000000000:ℚ) (6033359367464,6037806760110), powerIntervalFromScaled (102564698959246823/125000000000000000:ℚ) (7487102430515,7490262975523)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1055900582963,1066896923247), powerIntervalFromScaled (497627963/1284873600:ℚ) (1276604245168,1288771253943)⟩,⟨powerIntervalFromScaled (809708170145709201/1000000000000000000:ℚ) (7343245065018,7346552735634), powerIntervalFromScaled (862412283962764319/1000000000000000000:ℚ) (8052918970020,8055462484447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410), powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391)⟩,⟨powerIntervalFromScaled (773928409800909201/1000000000000000000:ℚ) (6873427828572,6877186950372), powerIntervalFromScaled (827372695853464319/1000000000000000000:ℚ) (7578790136397,7581854804606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1660329146621,1674124557468), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1923320327156,1937987282892)⟩,⟨powerIntervalFromScaled (744786567250809201/1000000000000000000:ℚ) (6498113825998,6502200104618), powerIntervalFromScaled (801969427596964319/1000000000000000000:ℚ) (7240797959624,7244207906342)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1276604245168,1288771253943), powerIntervalFromScaled (674132563/1606092000:ℚ) (1520041706753,1533295126769)⟩,⟨powerIntervalFromScaled (406613943245149379/500000000000000000:ℚ) (7389990255783,7393250565666), powerIntervalFromScaled (173160657484151719/200000000000000000:ℚ) (8099284453233,8101774781018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527)⟩,⟨powerIntervalFromScaled (388662304757249379/500000000000000000:ℚ) (6917599082426,6921317704315), powerIntervalFromScaled (166035241463731719/200000000000000000:ℚ) (7616388995733,7619413878928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1923320327156,1937987282892), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2207269459186,2222690853064)⟩,⟨powerIntervalFromScaled (372144156930399379/500000000000000000:ℚ) (6491755075194,6495846629570), powerIntervalFromScaled (160226335844391719/200000000000000000:ℚ) (7229735021231,7233155886617)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1520041706753,1533295126769), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1786526229052,1800762167916)⟩,⟨powerIntervalFromScaled (812064486827182913/1000000000000000000:ℚ) (7374528814045,7377804836778), powerIntervalFromScaled (864554527174579593/1000000000000000000:ℚ) (8082200248845,8084710219316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366)⟩,⟨powerIntervalFromScaled (776487403982182913/1000000000000000000:ℚ) (6906702003860,6910430655391), powerIntervalFromScaled (828778776502279593/1000000000000000000:ℚ) (7597640208759,7600684964756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2207269459186,2222690853064), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2512403984574,2528448068552)⟩,⟨powerIntervalFromScaled (739295896763582913/1000000000000000000:ℚ) (6428150339001,6432294164339), powerIntervalFromScaled (795831751931279593/1000000000000000000:ℚ) (7159870715380,7163359962765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1786526229052,1800762167916), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2076351549351,2091447489639)⟩,⟨powerIntervalFromScaled (403110442507590517/500000000000000000:ℚ) (7297023274201,7300377349007), powerIntervalFromScaled (107333682394952113/125000000000000000:ℚ) (8001840913246,8004442569945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836)⟩,⟨powerIntervalFromScaled (385714632297740517/500000000000000000:ℚ) (6840980984033,6844769592486), powerIntervalFromScaled (102899372152664613/125000000000000000:ℚ) (7522870693233,7525994029264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2512403984574,2528448068552), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2838940006569,2855460996577)⟩,⟨powerIntervalFromScaled (364909767160690517/500000000000000000:ℚ) (6307965631546,6312205714791), powerIntervalFromScaled (98260210450927113/125000000000000000:ℚ) (7031906426417,7035518340424)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2076351549351,2091447489639), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2389794379643,2405610071847)⟩,⟨powerIntervalFromScaled (397851911456471109/500000000000000000:ℚ) (7158186994276,7161677877440), powerIntervalFromScaled (84815623052086269/100000000000000000:ℚ) (7858919268346,7861681079604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339)⟩,⟨powerIntervalFromScaled (381082871531871109/500000000000000000:ℚ) (6721135900925,6725031468770), powerIntervalFromScaled (81344314377646269/100000000000000000:ℚ) (7392852122495,7396109518805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2838940006569,2855460996577), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3187083466483,3203922090659)⟩,⟨powerIntervalFromScaled (357936310515871109/500000000000000000:ℚ) (6132394464235,6136769149506), powerIntervalFromScaled (77189738479906269/100000000000000000:ℚ) (6847054972786,6850838078420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2389794379643,2405610071847), powerIntervalFromScaled (882523/1606092:ℚ) (2727116442618,2743494701224)⟩,⟨powerIntervalFromScaled (156104812809787291/200000000000000000:ℚ) (6959293271239,6962973287333), powerIntervalFromScaled (833027956599930903/1000000000000000000:ℚ) (7654695144712,7657679216417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859)⟩,⟨powerIntervalFromScaled (149743154497087291/200000000000000000:ℚ) (6548327623302,6552371922540), powerIntervalFromScaled (799545790373230903/1000000000000000000:ℚ) (7208807132006,7212248584878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3187083466483,3203922090659), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3557031141540,3574015139528)⟩,⟨powerIntervalFromScaled (139494404043707291/200000000000000000:ℚ) (5903172705320,5907712065160), powerIntervalFromScaled (753299047915930903/1000000000000000000:ℚ) (6607054513147,6611049004454)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2727116442618,2743494701224), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (87719641158128469/200000000000000000:ℚ) (2994725767565,2999996161293), powerIntervalFromScaled (427489177869212769/500000000000000000:ℚ) (7951569540218,7954227957204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (87719641158128469/200000000000000000:ℚ) (2994725767565,2999996161293), powerIntervalFromScaled (411602679309512769/500000000000000000:ℚ) (7523009487432,7526132678595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3557031141540,3574015139528), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (67580847613628469/200000000000000000:ℚ) (2044760964626,2049499658391), powerIntervalFromScaled (385993442923112769/500000000000000000:ℚ) (6848216467799,6851998520264)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (748725419764111849/1000000000000000000:ℚ) (6548451062436,6552495257784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (748725419764111849/1000000000000000000:ℚ) (6548451062436,6552495257784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8106435280247/10000000000000:ℚ) (7355658350199,7358953486233)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22570727118519,22655953002134)⟩,⟨powerIntervalFromScaled (30914506694874209/100000000000000000:ℚ) (1795255881615,1799757870993), powerIntervalFromScaled (177464109886475673/200000000000000000:ℚ) (8395445605519,8397587171766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412)⟩,⟨powerIntervalFromScaled (14157744160954209/100000000000000000:ℚ) (572711303233,575104920265), powerIntervalFromScaled (130573229352035673/200000000000000000:ℚ) (5359133666048,5364010957287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23294918987081,23386298452952)⟩,⟨powerIntervalFromScaled (39614814215884209/100000000000000000:ℚ) (2580361761173,2585464363131), powerIntervalFromScaled (192071018902835673/200000000000000000:ℚ) (9425370683973,9426184161482)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22570727118519,22655953002134), powerIntervalFromScaled (978180511/642436800:ℚ) (24796556044407,24901026614899)⟩,⟨powerIntervalFromScaled (627388434063382113/1000000000000000000:ℚ) (5055957447551,5060988609876), powerIntervalFromScaled (19114717804455139/20000000000000000:ℚ) (9359121144244,9360025185513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22110109084831,22191477248877)⟩,⟨powerIntervalFromScaled (394834894738282113/1000000000000000000:ℚ) (2567857176524,2572953278454), powerIntervalFromScaled (13695619072411139/20000000000000000:ℚ) (5746695522134,5751339875836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23294918987081,23386298452952), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25430225439717,25540349242231)⟩,⟨powerIntervalFromScaled (699807620919582113/1000000000000000000:ℚ) (5932114598809,5936633871826), powerIntervalFromScaled (20393363059119139/20000000000000000:ℚ) (10288615688847,10289043231818)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24796556044407,24901026614899), powerIntervalFromScaled (79676453/50190375:ℚ) (27135175289076,27260870952637)⟩,⟨powerIntervalFromScaled (149235132551072221/200000000000000000:ℚ) (6515851975601,6519923489261), powerIntervalFromScaled (1098280237669137637/1000000000000000000:ℚ) (11467665012383,11469958812346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22110109084831,22191477248877), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757)⟩,⟨powerIntervalFromScaled (95506193359552221/200000000000000000:ℚ) (3391494691461,3396846970658), powerIntervalFromScaled (788350640881137637/1000000000000000000:ℚ) (7061620006614,7065203737361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25430225439717,25540349242231), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27666411471550,27797062890515)⟩,⟨powerIntervalFromScaled (161908520457272221/200000000000000000:ℚ) (7341048478528,7344358364012), powerIntervalFromScaled (1151899431456937637/1000000000000000000:ℚ) (12294651029977,12298360870985)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27135175289076,27260870952637), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29587340545513,29736303205445)⟩,⟨powerIntervalFromScaled (865701999169801519/1000000000000000000:ℚ) (8097898310146,8100390233617), powerIntervalFromScaled (248378124706439511/200000000000000000:ℚ) (13722705075915,13729048957437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252)⟩,⟨powerIntervalFromScaled (558539409351701519/1000000000000000000:ℚ) (4265295348983,4270598686776), powerIntervalFromScaled (178098144782579511/200000000000000000:ℚ) (8439363196003,8441451735730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27666411471550,27797062890515), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30004108980120,30157122789074)⟩,⟨powerIntervalFromScaled (918825617417201519/1000000000000000000:ℚ) (8835098177611,8836694093055), powerIntervalFromScaled (256794516379019511/200000000000000000:ℚ) (14407261569560,14414946718380)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29587340545513,29736303205445), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30856232051958,31017612658851)⟩,⟨powerIntervalFromScaled (524877709976196059/500000000000000000:ℚ) (10735101519958,10736213683965), powerIntervalFromScaled (39232482778706821/31250000000000000:ℚ) (13941958196632,13948726342787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471)⟩,⟨powerIntervalFromScaled (350814166050746059/500000000000000000:ℚ) (5954707219457,5959210669235), powerIntervalFromScaled (27573813702519321/31250000000000000:ℚ) (8326899133558,8329122794077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30004108980120,30157122789074), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31211216498580,31376115255604)⟩,⟨powerIntervalFromScaled (545716131706546059/500000000000000000:ℚ) (11363361631729,11365482904158), powerIntervalFromScaled (20176401696779973/15625000000000000:ℚ) (14527359384808,14535284817449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30856232051958,31017612658851), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32153781982766,32328113285537)⟩,⟨powerIntervalFromScaled (111279618902793411/100000000000000000:ℚ) (11689752622468,11692418383932), powerIntervalFromScaled (662579484418363263/500000000000000000:ℚ) (15087339797372,15096404593641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176)⟩,⟨powerIntervalFromScaled (74326338255753411/100000000000000000:ℚ) (6478681013767,6482783386965), powerIntervalFromScaled (464886221650313263/500000000000000000:ℚ) (8989514556290,8990911181168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31211216498580,31376115255604), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32443929858181,32621190947755)⟩,⟨powerIntervalFromScaled (114829463369013411/100000000000000000:ℚ) (12238485659166,12242096689047), powerIntervalFromScaled (677233367529263263/500000000000000000:ℚ) (15577260488805,15587347092135)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32153781982766,32328113285537), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33480077918819,33667899879027)⟩,⟨powerIntervalFromScaled (235200370044171129/200000000000000000:ℚ) (12672260449895,12676644277247), powerIntervalFromScaled (69754537091563587/50000000000000000:ℚ) (16264455681295,16276013388019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066)⟩,⟨powerIntervalFromScaled (156888914887511129/200000000000000000:ℚ) (7010491978528,7014124090708), powerIntervalFromScaled (48838051576758587/50000000000000000:ℚ) (9661859047217,9662343744726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32443929858181,32621190947755), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33702322639121,33892429509125)⟩,⟨powerIntervalFromScaled (241003327552471129/200000000000000000:ℚ) (13131581286723,13136807093515), powerIntervalFromScaled (70877185242053587/50000000000000000:ℚ) (16648262948126,16660660899271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33480077918819,33667899879027), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34835206062049,35037065757963)⟩,⟨powerIntervalFromScaled (619682975775392527/500000000000000000:ℚ) (13681971051660,13688236673218), powerIntervalFromScaled (1465227250858257179/1000000000000000000:ℚ) (17472654864156,17486901014798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351)⟩,⟨powerIntervalFromScaled (412581590913342527/500000000000000000:ℚ) (7549199104562,7552294893329), powerIntervalFromScaled (1023317865097057179/1000000000000000000:ℚ) (10342456801641,10342965423247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33702322639121,33892429509125), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34986467331046,35189909416843)⟩,⟨powerIntervalFromScaled (630795211790492527/500000000000000000:ℚ) (14041857174102,14048820307241), powerIntervalFromScaled (1480511616746257179/1000000000000000000:ℚ) (17739550526510,17754407362386)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34835206062049,35037065757963), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36219251282124,36435702815770)⟩,⟨powerIntervalFromScaled (1302882337666906231/1000000000000000000:ℚ) (14718274561919,14726584950929), powerIntervalFromScaled (383890332201747973/250000000000000000:ℚ) (18711326212070,18728455598024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613)⟩,⟨powerIntervalFromScaled (865410816836806231/1000000000000000000:ℚ) (8093913859665,8096410367991), powerIntervalFromScaled (267358349622822973/250000000000000000:ℚ) (11030333606686,11031913458209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34986467331046,35189909416843), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36296435367840,36513708018580)⟩,⟨powerIntervalFromScaled (1318008464566606231/1000000000000000000:ℚ) (14968560687423,14977381229426), powerIntervalFromScaled (385840462271997973/250000000000000000:ℚ) (18850343265412,18867803882877)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36219251282124,36435702815770), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (683272564106087231/500000000000000000:ℚ) (15780599843820,15791117207056), powerIntervalFromScaled (803043066274283809/500000000000000000:ℚ) (19979893960136,20000100618321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (452589703196437231/500000000000000000:ℚ) (8643794176807,8645631530842), powerIntervalFromScaled (557549225638883809/500000000000000000:ℚ) (11725099488665,11727825022957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36296435367840,36513708018580), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (687131768391887231/500000000000000000:ℚ) (15910973869987,15921769441973), powerIntervalFromScaled (803043066274283809/500000000000000000:ℚ) (19979893960136,20000100618321)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T9Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T9Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (461763727/1070728000:ℚ) (1612082342736,1625697787190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (4253796047/12848736000:ℚ) (908276920283,918373019198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1612082342736,1625697787190), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2546297956460,2562400244073)⟩,⟨powerIntervalFromScaled (53132006781472221/200000000000000000:ℚ) (1438171196731,1442244094160), powerIntervalFromScaled (11196099889185139/20000000000000000:ℚ) (4279441803732,4284742040903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432), powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117)⟩,⟨powerIntervalFromScaled (74006536300592221/200000000000000000:ℚ) (2335345992261,2340304561853), powerIntervalFromScaled (12769837117001139/20000000000000000:ℚ) (5187397294541,5192364910778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (908276920283,918373019198), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1678389816373,1692250917341)⟩,⟨powerIntervalFromScaled (70534993316112221/200000000000000000:ℚ) (2176836712510,2181682338244), powerIntervalFromScaled (12603710734091139/20000000000000000:ℚ) (5088968262766,5093983928998)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2546297956460,2562400244073), powerIntervalFromScaled (499341369/856582400:ℚ) (3100370741247,3117147446976)⟩,⟨powerIntervalFromScaled (40738258959084209/100000000000000000:ℚ) (2688116272844,2693271267351), powerIntervalFromScaled (549499619033059183/1000000000000000000:ℚ) (4164682813529,4170006216660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1928927979369,1943611621701)⟩,⟨powerIntervalFromScaled (52473617211834209/100000000000000000:ℚ) (3892996916443,3898356543562), powerIntervalFromScaled (653581419922259183/1000000000000000000:ℚ) (5367725498642,5372598058130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1678389816373,1692250917341), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2159774005325,2175081590336)⟩,⟨powerIntervalFromScaled (50158917525484209/100000000000000000:ℚ) (3644353105738,3649721684108), powerIntervalFromScaled (636290433041759183/1000000000000000000:ℚ) (5161252575839,5166233222777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3100370741247,3117147446976), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (214598909028328563/500000000000000000:ℚ) (2901292636342,2906532944500), powerIntervalFromScaled (113413635018855673/200000000000000000:ℚ) (4360914091547,4366195151444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1928927979369,1943611621701), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (279867308155078563/500000000000000000:ℚ) (4278654741833,4283955153306), powerIntervalFromScaled (136842490256415673/200000000000000000:ℚ) (5739717238443,5744366131075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2159774005325,2175081590336), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204)⟩,⟨powerIntervalFromScaled (264956277319578563/500000000000000000:ℚ) (3949307702774,3954662031669), powerIntervalFromScaled (132225569737295673/200000000000000000:ℚ) (5458637713415,5463458983197)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4042767079981,4059674942355)⟩,⟨powerIntervalFromScaled (469394800205688151/1000000000000000000:ℚ) (3307292915555,3312633761653), powerIntervalFromScaled (269243592742545103/500000000000000000:ℚ) (4043146955024,4048489861586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2671381372478,2687680642455)⟩,⟨powerIntervalFromScaled (606594230195688151/1000000000000000000:ℚ) (4812693644568,4817829174985), powerIntervalFromScaled (334455152359545103/500000000000000000:ℚ) (5552897866941,5557663628386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3005953493735,3022650047397)⟩,⟨powerIntervalFromScaled (573097289701488151/1000000000000000000:ℚ) (4428911858155,4434175211653), powerIntervalFromScaled (319568941379995103/500000000000000000:ℚ) (5195077622698,5200041374466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4042767079981,4059674942355), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4386994240499,4403683155066)⟩,⟨powerIntervalFromScaled (116956890469000783/250000000000000000:ℚ) (3291150565044,3296488864549), powerIntervalFromScaled (66983178962521823/125000000000000000:ℚ) (4014380971632,4019727720656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2671381372478,2687680642455), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083)⟩,⟨powerIntervalFromScaled (152933675943575783/250000000000000000:ℚ) (4872476439859,4877587948726), powerIntervalFromScaled (84125500306309323/125000000000000000:ℚ) (5602684761899,5607420260910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3005953493735,3022650047397), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3321691351048,3338604645245)⟩,⟨powerIntervalFromScaled (143583853214525783/250000000000000000:ℚ) (4442916851616,4448176368459), powerIntervalFromScaled (79943348790596823/125000000000000000:ℚ) (5199940801793,5204902098023)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4386994240499,4403683155066), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4746433400319,4762760969433)⟩,⟨powerIntervalFromScaled (462309198596709201/1000000000000000000:ℚ) (3234511564159,3239840011150), powerIntervalFromScaled (529302918209164319/1000000000000000000:ℚ) (3942662544781,3948017560166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359)⟩,⟨powerIntervalFromScaled (612967591404109201/1000000000000000000:ℚ) (4886849390872,4891954964556), powerIntervalFromScaled (673205226521164319/1000000000000000000:ℚ) (5605135640826,5609869633397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3321691351048,3338604645245), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3654494475861,3671486455876)⟩,⟨powerIntervalFromScaled (571436649952409201/1000000000000000000:ℚ) (4410149566217,4415417958403), powerIntervalFromScaled (635833207154264319/1000000000000000000:ℚ) (5155827677460,5160811004053)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4746433400319,4762760969433), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4931887012611,4947978508758)⟩,⟨powerIntervalFromScaled (235879774145699379/500000000000000000:ℚ) (3331696763607,3337041241614), powerIntervalFromScaled (10127751273687881/20000000000000000:ℚ) (3695469480372,3700838185156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3390537865877,3407479563539)⟩,⟨powerIntervalFromScaled (312904721406649379/500000000000000000:ℚ) (5037352572600,5042392330215), powerIntervalFromScaled (13142005284007881/20000000000000000:ℚ) (5410057068755,5414906023064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3654494475861,3671486455876), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3827335745543,3844312618894)⟩,⟨powerIntervalFromScaled (291063068638899379/500000000000000000:ℚ) (4531361594726,4536595403759), powerIntervalFromScaled (12311629122603881/20000000000000000:ℚ) (4917365983185,4922458751220)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4931887012611,4947978508758), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5121178713961,5136996156201)⟩,⟨powerIntervalFromScaled (465946182096191451/1000000000000000000:ℚ) (3271805643099,3277140738609), powerIntervalFromScaled (100055002135291719/200000000000000000:ℚ) (3630392901006,3635761263694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3390537865877,3407479563539), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543)⟩,⟨powerIntervalFromScaled (623397934861991451/1000000000000000000:ℚ) (5008980279539,5014032951938), powerIntervalFromScaled (130881985069971719/200000000000000000:ℚ) (5377682915289,5382549965888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3827335745543,3844312618894), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4004491034411,4021415104513)⟩,⟨powerIntervalFromScaled (577504287264991451/1000000000000000000:ℚ) (4478825141762,4484074527975), powerIntervalFromScaled (122146027476651719/200000000000000000:ℚ) (4860775158111,4865891453290)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5121178713961,5136996156201), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5511321589727,5526473895697)⟩,⟨powerIntervalFromScaled (439493314049082913/1000000000000000000:ℚ) (3003671257856,3008944306854), powerIntervalFromScaled (504440826453779593/1000000000000000000:ℚ) (3674704078616,3680072857215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812)⟩,⟨powerIntervalFromScaled (603779205137582913/1000000000000000000:ℚ) (4780054530360,4785202719619), powerIntervalFromScaled (662009059523079593/1000000000000000000:ℚ) (5469285171156,5474100288912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4004491034411,4021415104513), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4371804690016,4388505963794)⟩,⟨powerIntervalFromScaled (553290107239382913/1000000000000000000:ℚ) (4206778256258,4212093690554), powerIntervalFromScaled (616109594408779593/1000000000000000000:ℚ) (4923539238087,4928629382018)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5511321589727,5526473895697), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5916950860353,5931276939661)⟩,⟨powerIntervalFromScaled (211118970006490517/500000000000000000:ℚ) (2832723144689,2837938588234), powerIntervalFromScaled (60773740386514613/125000000000000000:ℚ) (3481839191993,3487200349288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812), powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832)⟩,⟨powerIntervalFromScaled (296698753047940517/500000000000000000:ℚ) (4660292526564,4665484364354), powerIntervalFromScaled (81332177417439613/125000000000000000:ℚ) (5332630030864,5337521791732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4371804690016,4388505963794), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4756554937865,4772870471605)⟩,⟨powerIntervalFromScaled (269039293409290517/500000000000000000:ℚ) (4038659520433,4044003046111), powerIntervalFromScaled (75017701632902113/125000000000000000:ℚ) (4737982325039,4743146352076)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5916950860353,5931276939661), powerIntervalFromScaled (536919011/642436800:ℚ) (6775011954168,6787178672172)⟩,⟨powerIntervalFromScaled (178773481440221109/500000000000000000:ℚ) (2220970851423,2225849565899), powerIntervalFromScaled (480312308528930903/1000000000000000000:ℚ) (3420432245424,3425787745961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (271283957505171109/500000000000000000:ℚ) (4088049963381,4093386276246), powerIntervalFromScaled (651721482634530903/1000000000000000000:ℚ) (5345393072549,5350277889357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4756554937865,4772870471605), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5578824105430,5593848176017)⟩,⟨powerIntervalFromScaled (238440006247971109/500000000000000000:ℚ) (3384733295983,3390084770710), powerIntervalFromScaled (596351900777730903/1000000000000000000:ℚ) (4694276104012,4699456007113)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6775011954168,6787178672172), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225094402291712769/500000000000000000:ℚ) (3111209596000,3116511556319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (317801864401062769/500000000000000000:ℚ) (5153105640891,5158090308913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5578824105430,5593848176017), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (284903794728612769/500000000000000000:ℚ) (4391768574721,4397041790347)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4678663153723/10000000000000:ℚ) (3291549419543,3296887783360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14754448996483,14781041840807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3504141840807/10000000000000:ℚ) (2156452324882,2161282228517)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723), powerIntervalFromScaled (574496653/428291200:ℚ) (18858382478403,18913849248476)⟩,⟨powerIntervalFromScaled (328885324149482913/1000000000000000000:ℚ) (1965413716023,1970082229267), powerIntervalFromScaled (708012319411830903/1000000000000000000:ℚ) (6034138380847,6038585210767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497)⟩,⟨powerIntervalFromScaled (28292401877482913/1000000000000000000:ℚ) (54306309427,54720947121), powerIntervalFromScaled (375054209313930903/1000000000000000000:ℚ) (2381855226151,2386843906600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14754448996483,14781041840807), powerIntervalFromScaled (15788353/12092928:ℚ) (17788510285954,17836006947757)⟩,⟨powerIntervalFromScaled (212205603267082913/1000000000000000000:ℚ) (1035309507855,1038739259882), powerIntervalFromScaled (600228089339930903/1000000000000000000:ℚ) (4738981138747,4744144796081)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18858382478403,18913849248476), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20427448324337,20495112049947)⟩,⟨powerIntervalFromScaled (569043543380309201/1000000000000000000:ℚ) (4383156074521,4388431511633), powerIntervalFromScaled (157518983386451719/200000000000000000:ℚ) (7051718870342,7055312012567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16970050813208,17011652025323)⟩,⟨powerIntervalFromScaled (238449015621609201/1000000000000000000:ℚ) (1227870952627,1231632196423), powerIntervalFromScaled (87849782893971719/200000000000000000:ℚ) (3001227951090,3006500278709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17788510285954,17836006947757), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19420245181725,19480012047749)⟩,⟨powerIntervalFromScaled (462056324135409201/1000000000000000000:ℚ) (3231923592726,3237251555164), powerIntervalFromScaled (137216983342491719/200000000000000000:ℚ) (5762711611007,5767345500588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20427448324337,20495112049947), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420)⟩,⟨powerIntervalFromScaled (662727126874888151/1000000000000000000:ℚ) (5477966259130,5482776338655), powerIntervalFromScaled (112408184767534323/125000000000000000:ℚ) (8561300425458,8563239997115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16970050813208,17011652025323), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (316987375761988151/1000000000000000000:ℚ) (1862270985338,1866841251204), powerIntervalFromScaled (66929011388671823/125000000000000000:ℚ) (4009632605160,4014979959612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19420245181725,19480012047749), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242)⟩,⟨powerIntervalFromScaled (562006812613688151/1000000000000000000:ℚ) (4304088577904,4309383250248), powerIntervalFromScaled (100625579252809323/125000000000000000:ℚ) (7280924363205,7284294500433)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420), powerIntervalFromScaled (443741869/302323200:ℚ) (22907795320330,22995872041637)⟩,⟨powerIntervalFromScaled (791084015533747921/1000000000000000000:ℚ) (7097468063473,7101017550044), powerIntervalFromScaled (184262490676535673/200000000000000000:ℚ) (8870103221810,8871654301656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19221500660169,19279737694553)⟩,⟨powerIntervalFromScaled (430106894862947921/1000000000000000000:ℚ) (2910287213255,2915530606405), powerIntervalFromScaled (109939803734855673/200000000000000000:ℚ) (4166893915213,4172216915157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22012640610708,22093198178503)⟩,⟨powerIntervalFromScaled (697591376452647921/1000000000000000000:ℚ) (5904650636941,5909188976039), powerIntervalFromScaled (166209013413855673/200000000000000000:ℚ) (7628053519929,7631066005358)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22907795320330,22995872041637), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23768569823375,23864031053147)⟩,⟨powerIntervalFromScaled (418830964596278563/500000000000000000:ℚ) (7717070557863,7719987577654), powerIntervalFromScaled (38915834229155971/40000000000000000:ℚ) (9605976437892,9606539595071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19221500660169,19279737694553), powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242)⟩,⟨powerIntervalFromScaled (234516231588228563/500000000000000000:ℚ) (3303558670479,3308898937706), powerIntervalFromScaled (23739144801535971/40000000000000000:ℚ) (4661224513972,4666416029265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22012640610708,22093198178503), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22915624696488,23003767913186)⟩,⟨powerIntervalFromScaled (374073229115178563/500000000000000000:ℚ) (6541044421431,6545094844409), powerIntervalFromScaled (35474781669311971/40000000000000000:ℚ) (8389203524595,8391352600470)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23768569823375,23864031053147), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24646418633815,24749560777318)⟩,⟨powerIntervalFromScaled (220856515341770279/250000000000000000:ℚ) (8341593199177,8343799330417), powerIntervalFromScaled (1023705492410859183/1000000000000000000:ℚ) (10348180344779,10348697609539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20806420709303,20877116357875)⟩,⟨powerIntervalFromScaled (126780565688495279/250000000000000000:ℚ) (3703315966377,3708684598921), powerIntervalFromScaled (636461050466559183/1000000000000000000:ℚ) (5163277381694,5168257026339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22915624696488,23003767913186), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23838132456395,23934196886726)⟩,⟨powerIntervalFromScaled (199532887169595279/250000000000000000:ℚ) (7190160554920,7193620276514), powerIntervalFromScaled (942169103351659183/1000000000000000000:ℚ) (9165401149744,9166566071821)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24646418633815,24749560777318), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25091760283611,25198855200859)⟩,⟨powerIntervalFromScaled (475051851196099331/500000000000000000:ℚ) (9278543573605,9279556844225), powerIntervalFromScaled (257089058598932789/250000000000000000:ℚ) (10416929083534,10417550527243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20806420709303,20877116357875), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21213202150433,21287188037604)⟩,⟨powerIntervalFromScaled (283051954970499331/500000000000000000:ℚ) (4350069803925,4355353545338), powerIntervalFromScaled (159297379517557789/250000000000000000:ℚ) (5171925312872,5176900663709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23838132456395,23934196886726), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24306725611957,24406877932659)⟩,⟨powerIntervalFromScaled (434637542325099331/500000000000000000:ℚ) (8146841814629,8149277186899), powerIntervalFromScaled (237289626893932789/250000000000000000:ℚ) (9265042651772,9266074124532)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25091760283611,25198855200859), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25541387684931,25652510869637)⟩,⟨powerIntervalFromScaled (97289336264954209/100000000000000000:ℚ) (9605940426132,9606503633720), powerIntervalFromScaled (1052624330140483147/1000000000000000000:ℚ) (10777986752548,10779166122897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21213202150433,21287188037604), powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719)⟩,⟨powerIntervalFromScaled (58503754933174209/100000000000000000:ℚ) (4564554913621,4569778422331), powerIntervalFromScaled (657529613648683147/1000000000000000000:ℚ) (5415229326036,5420075362987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24306725611957,24406877932659), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24780221054476,24884546885456)⟩,⟨powerIntervalFromScaled (89438989548414209/100000000000000000:ℚ) (8493479182649,8495501924582), powerIntervalFromScaled (975827931722383147/1000000000000000000:ℚ) (9648358923703,9648862618726)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25541387684931,25652510869637), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25995306479895,26110533884252)⟩,⟨powerIntervalFromScaled (199094349284867669/200000000000000000:ℚ) (9933822823921,9933919011930), powerIntervalFromScaled (21533732343161139/20000000000000000:ℚ) (11139790354499,11141546554202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22039469376086,22120249864648)⟩,⟨powerIntervalFromScaled (120750922898907669/200000000000000000:ℚ) (4779769721285,4784918019579), powerIntervalFromScaled (13553164303953139/20000000000000000:ℚ) (5659459079273,5664159282050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24780221054476,24884546885456), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25258625794848,25367211324632)⟩,⟨powerIntervalFromScaled (183871016675767669/200000000000000000:ℚ) (8842547342405,8844133733608), powerIntervalFromScaled (20047087223921139/20000000000000000:ℚ) (10034411852446,10034462195771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25995306479895,26110533884252), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26453522271945,26572930303978)⟩,⟨powerIntervalFromScaled (508918442387034777/500000000000000000:ℚ) (10261633961066,10262021027478), powerIntervalFromScaled (550270464822829763/500000000000000000:ℚ) (11502164179019,11504515349877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22039469376086,22120249864648), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231)⟩,⟨powerIntervalFromScaled (311126587196584777/500000000000000000:ℚ) (4995529507569,5000588220851), powerIntervalFromScaled (348786598385479763/500000000000000000:ℚ) (5904425519009,5908964013621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25258625794848,25367211324632), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25741946791793,25854878773962)⟩,⟨powerIntervalFromScaled (472084408134684777/500000000000000000:ℚ) (9193874386722,9195001334998), powerIntervalFromScaled (514367888322029763/500000000000000000:ℚ) (10422545931972,10423175916601)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26453522271945,26572930303978), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26916040626420,27039706147380)⟩,⟨powerIntervalFromScaled (1039986856275785147/1000000000000000000:ℚ) (10589483702729,10590369542116), powerIntervalFromScaled (562092577334573427/500000000000000000:ℚ) (11864936677048,11867900204819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22882715645328,22970579447486)⟩,⟨powerIntervalFromScaled (640531344921285147/1000000000000000000:ℚ) (5211656115016,5216611468689), powerIntervalFromScaled (358636242339873427/500000000000000000:ℚ) (6149945787660,6154307343281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25741946791793,25854878773962), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26230190952701,26347556702384)⟩,⟨powerIntervalFromScaled (968829308260585147/1000000000000000000:ℚ) (9547293260759,9547938299963), powerIntervalFromScaled (527485105084773427/500000000000000000:ℚ) (10813093648554,10814328221494)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26916040626420,27039706147380), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27148914993455,27274738222774)⟩,⟨powerIntervalFromScaled (537080150429993349/500000000000000000:ℚ) (11101627575260,11103322110637), powerIntervalFromScaled (1124004312692470927/1000000000000000000:ℚ) (11862148564799,11865107323739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22882715645328,22970579447486), powerIntervalFromScaled (151445394359/102789888000:ℚ) (23096185745190,23185865935062)⟩,⟨powerIntervalFromScaled (335413901375393349/500000000000000000:ℚ) (5576200660989,5580952338716), powerIntervalFromScaled (715117083921270927/1000000000000000000:ℚ) (6122928228223,6127309964544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26230190952701,26347556702384), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26476161364368,26595776915516)⟩,⟨powerIntervalFromScaled (502787666744043349/500000000000000000:ℚ) (10081550640176,10081670225923), powerIntervalFromScaled (1056108181966670927/1000000000000000000:ℚ) (10830136752850,10831398184765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27148914993455,27274738222774), powerIntervalFromScaled (819326371/513949440:ℚ) (27382867071120,27510867392904)⟩,⟨powerIntervalFromScaled (1085207221556982113/1000000000000000000:ℚ) (11268807580788,11270773661937), powerIntervalFromScaled (227106075811520559/200000000000000000:ℚ) (12040262983782,12043528308400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (23096185745190,23185865935062), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345)⟩,⟨powerIntervalFromScaled (679934296730482113/1000000000000000000:ℚ) (5687289686859,5691972283827), powerIntervalFromScaled (144933440880340559/200000000000000000:ℚ) (6242922771945,6247213561538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26476161364368,26595776915516), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26723365134453,26845252524866)⟩,⟨powerIntervalFromScaled (1017931858648282113/1000000000000000000:ℚ) (10263032747314,10263421909562), powerIntervalFromScaled (213793778450760559/200000000000000000:ℚ) (11023335468508,11024904099049)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27382867071120,27510867392904), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27617897544614,27748094398902)⟩,⟨powerIntervalFromScaled (548099745718178393/500000000000000000:ℚ) (11435940804658,11438181982375), powerIntervalFromScaled (1147002582295637637/1000000000000000000:ℚ) (12218374318034,12221950057852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23526321318735,23619689369871)⟩,⟨powerIntervalFromScaled (344492428485628393/500000000000000000:ℚ) (5798381010124,5802991362229), powerIntervalFromScaled (734162079392537637/1000000000000000000:ℚ) (6362951188863,6367147643553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26723365134453,26845252524866), powerIntervalFromScaled (650887221919/411159552000:ℚ) (26971803112309,27095984449012)⟩,⟨powerIntervalFromScaled (515124648884828393/500000000000000000:ℚ) (10444954037959,10445618140159), powerIntervalFromScaled (1081791587306637637/1000000000000000000:ℚ) (11217032483333,11218914077299)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27617897544614,27748094398902), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27854007096858,27986419979469)⟩,⟨powerIntervalFromScaled (27678422127498347/25000000000000000:ℚ) (11603007999992,11605527736831), powerIntervalFromScaled (289605169504070569/250000000000000000:ℚ) (12396462653224,12400352566107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23526321318735,23619689369871), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384)⟩,⟨powerIntervalFromScaled (17449481562800847/25000000000000000:ℚ) (5909454454397,5913989471989), powerIntervalFromScaled (185900367301945569/250000000000000000:ℚ) (6482992737598,6487091547077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (26971803112309,27095984449012), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27221476144225,27347973603265)⟩,⟨powerIntervalFromScaled (26063186046735847/25000000000000000:ℚ) (10627295260960,10628239588559), powerIntervalFromScaled (273644010098970569/250000000000000000:ℚ) (11411208034407,11413408276153)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27854007096858,27986419979469), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28091196408513,28225844870886)⟩,⟨powerIntervalFromScaled (279504794920749573/250000000000000000:ℚ) (11769990142154,11772791812805), powerIntervalFromScaled (292446106143708163/250000000000000000:ℚ) (12574508295781,12578716048289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23960722241457,24057851993860)⟩,⟨powerIntervalFromScaled (176729323722899573/250000000000000000:ℚ) (6020490159018,6024946826593), powerIntervalFromScaled (188246284218058163/250000000000000000:ℚ) (6603026985782,6607024917318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27221476144225,27347973603265), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27472385073462,27601220899694)⟩,⟨powerIntervalFromScaled (263691521104924573/250000000000000000:ℚ) (10810037406649,10811267167277), powerIntervalFromScaled (276830506863908163/250000000000000000:ℚ) (11605842596963,11608367090565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28091196408513,28225844870886), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28329466157993,28466369807036)⟩,⟨powerIntervalFromScaled (564423077399912461/500000000000000000:ℚ) (11936868424129,11939955315806), powerIntervalFromScaled (1181093583013816869/1000000000000000000:ℚ) (12752491768406,12757020936151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23960722241457,24057851993860), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527)⟩,⟨powerIntervalFromScaled (357899369047112461/500000000000000000:ℚ) (6131468569873,6135843945748), powerIntervalFromScaled (762312848062916869/1000000000000000000:ℚ) (6723033801327,6726927699452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27472385073462,27601220899694), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27724530740268,27855727247152)⟩,⟨powerIntervalFromScaled (533482510647362461/500000000000000000:ℚ) (10993161700453,10994682024123), powerIntervalFromScaled (1120029327025416869/1000000000000000000:ℚ) (11800916878195,11803771147618)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28329466157993,28466369807036), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28568817021486,28707995519418)⟩,⟨powerIntervalFromScaled (1139617592490398477/1000000000000000000:ℚ) (12103624252090,12106999564913), powerIntervalFromScaled (9538783336037021/8000000000000000:ℚ) (12930393805729,12935247873737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24399394298005,24500360059886)⟩,⟨powerIntervalFromScaled (724623378497598477/1000000000000000000:ℚ) (6242370430679,6246661646655), powerIntervalFromScaled (6172674968411421/8000000000000000:ℚ) (6842993344103,6846780130298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27724530740268,27855727247152), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27977913981904,28111493551299)⟩,⟨powerIntervalFromScaled (1079124050717898477/1000000000000000000:ℚ) (11176649596757,11178465536065), powerIntervalFromScaled (9061581761541821/8000000000000000:ℚ) (11996411811325,11999601300596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28568817021486,28707995519418), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28809249672962,28950722737166)⟩,⟨powerIntervalFromScaled (1150333277169963117/1000000000000000000:ℚ) (12270239241136,12273906088527), powerIntervalFromScaled (1203547192792473867/1000000000000000000:ℚ) (13108195350153,13113377713225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24399394298005,24500360059886), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735)⟩,⟨powerIntervalFromScaled (733391004821863117/1000000000000000000:ℚ) (6353176774707,6357381035726), powerIntervalFromScaled (780799476649373867/1000000000000000000:ℚ) (6962886058051,6966562730422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27977913981904,28111493551299), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28232535632672,28368520714629)⟩,⟨powerIntervalFromScaled (1091242973211763117/1000000000000000000:ℚ) (11360482773052,11362599303382), powerIntervalFromScaled (1145326990538773867/1000000000000000000:ℚ) (12192308549927,12195838623317)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28809249672962,28950722737166), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29050764784199,29194552187065)⟩,⟨powerIntervalFromScaled (580496497789369049/500000000000000000:ℚ) (12436695211179,12440656620255), powerIntervalFromScaled (1214691179141821829/1000000000000000000:ℚ) (13285877547827,13291391510916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24842343232191,24947219777183)⟩,⟨powerIntervalFromScaled (371050704040469049/500000000000000000:ℚ) (6463868916916,6467983500709), powerIntervalFromScaled (789957938153621829/1000000000000000000:ℚ) (7082692663654,7086256296590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28232535632672,28368520714629), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28488396523928,28626809636491)⟩,⟨powerIntervalFromScaled (551660795774869049/500000000000000000:ℚ) (11544643124324,11547065144060), powerIntervalFromScaled (1157916924084421829/1000000000000000000:ℚ) (12388588462477,12392464404682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29050764784199,29194552187065), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29293363024790,29439484593568)⟩,⟨powerIntervalFromScaled (234319307346912221/200000000000000000:ℚ) (12602974183004,12607233094977), powerIntervalFromScaled (1225779647284529757/1000000000000000000:ℚ) (13463421744797,13469270523374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24842343232191,24947219777183), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680)⟩,⟨powerIntervalFromScaled (150150876306752221/200000000000000000:ℚ) (6574428446456,6578450703184), powerIntervalFromScaled (799059531295729757/1000000000000000000:ℚ) (7202394150792,7205841894629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28488396523928,28626809636491), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28745497484113,28886361213118)⟩,⟨powerIntervalFromScaled (223071942141492221/200000000000000000:ℚ) (11729112757663,11731845088401), powerIntervalFromScaled (1170467309239529757/1000000000000000000:ℚ) (12585233127145,12589460143478)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29293363024790,29439484593568), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29537045062162,29685520678813)⟩,⟨powerIntervalFromScaled (1182143691885435889/1000000000000000000:ℚ) (12769058374446,12773617645025), powerIntervalFromScaled (247362474173799511/200000000000000000:ℚ) (13640809483270,13646996203707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25289574747610,25398437312027)⟩,⟨powerIntervalFromScaled (759349720639035889/1000000000000000000:ℚ) (6684837219557,6688764571442), powerIntervalFromScaled (161620806838079511/200000000000000000:ℚ) (7321971771912,7325300852578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28745497484113,28886361213118), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29003839338774,29147176337645)⟩,⟨powerIntervalFromScaled (1127357137817735889/1000000000000000000:ℚ) (11913873987108,11916921373879), powerIntervalFromScaled (236595587350439511/200000000000000000:ℚ) (12782224326779,12786807543363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29537045062162,29685520678813), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29781811561592,29932661162636)⟩,⟨powerIntervalFromScaled (1192634254465196977/1000000000000000000:ℚ) (12934930196739,12939792596535), powerIntervalFromScaled (38993410184713547/31250000000000000:ℚ) (13818022498034,13824550197984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25289574747610,25398437312027), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404)⟩,⟨powerIntervalFromScaled (767887223009996977/1000000000000000000:ℚ) (6795077352738,6798907293685), powerIntervalFromScaled (25534100852738547/31250000000000000:ℚ) (7441407035538,7444614754195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29003839338774,29147176337645), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29263422910582,29409255900138)⟩,⟨powerIntervalFromScaled (1139313682126396977/1000000000000000000:ℚ) (12098909328715,12102276440206), powerIntervalFromScaled (37357768739407297/31250000000000000:ℚ) (12979544044111,12984488508076)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29781811561592,29932661162636), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30027663186222,30180906762592)⟩,⟨powerIntervalFromScaled (1203068020049212689/1000000000000000000:ℚ) (13100572250972,13105740465910), powerIntervalFromScaled (629354845372667951/500000000000000000:ℚ) (13995042712989,14001914341773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25741094508254,25854018788385)⟩,⟨powerIntervalFromScaled (776366688371012689/1000000000000000000:ℚ) (6905131216338,6908861311553), powerIntervalFromScaled (413010446662317951/500000000000000000:ℚ) (7560681700057,7563765432733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29263422910582,29409255900138), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29524249019358,29672600787611)⟩,⟨powerIntervalFromScaled (1151229154948212689/1000000000000000000:ℚ) (12284201495786,12287892924568), powerIntervalFromScaled (603939546623617951/500000000000000000:ℚ) (13177174457124,13182485136812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30027663186222,30180906762592), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30274600597072,30430258193966)⟩,⟨powerIntervalFromScaled (303361196577976307/250000000000000000:ℚ) (13265967324684,13271443956411), powerIntervalFromScaled (253914769196223463/200000000000000000:ℚ) (14171852237817,14179070656810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25741094508254,25854018788385), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959)⟩,⟨powerIntervalFromScaled (196196979628776307/250000000000000000:ℚ) (7014981428341,7018609313944), powerIntervalFromScaled (166978563456083463/200000000000000000:ℚ) (7679777767802,7682734965023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29524249019358,29672600787611), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29786318482092,29937211884056)⟩,⟨powerIntervalFromScaled (290775842406376307/250000000000000000:ℚ) (12469733394321,12473753657076), powerIntervalFromScaled (244053842998023463/200000000000000000:ℚ) (13375097934641,13380779719808)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30274600597072,30430258193966), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30522624453055,30680716169795)⟩,⟨powerIntervalFromScaled (1223764352985536767/1000000000000000000:ℚ) (13431098388575,13436885954878), powerIntervalFromScaled (64019068722786549/50000000000000000:ℚ) (14348433364764,14356001347789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26196908139108,26313970288551)⟩,⟨powerIntervalFromScaled (793150717263336767/1000000000000000000:ℚ) (7124610848493,7128134231122), powerIntervalFromScaled (42185339316566549/50000000000000000:ℚ) (7798677479401,7801505665809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29786318482092,29937211884056), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30049632112965,30203090070460)⟩,⟨powerIntervalFromScaled (1174936141487536767/1000000000000000000:ℚ) (12655488118634,12659841656391), powerIntervalFromScaled (61630938226111549/50000000000000000:ℚ) (13573297032048,13579354734076)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30522624453055,30680716169795), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30771735410995,30932281400875)⟩,⟨powerIntervalFromScaled (24680530436397443/20000000000000000:ℚ) (13595948593335,13602049528554), powerIntervalFromScaled (645566030595462449/500000000000000000:ℚ) (14524768565515,14532688799237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26196908139108,26313970288551), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036)⟩,⟨powerIntervalFromScaled (16029097808503443/20000000000000000:ℚ) (7234002572683,7237419229090), powerIntervalFromScaled (426231294903512449/500000000000000000:ℚ) (7917363308356,7920060082327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30049632112965,30203090070460), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30314190723372,30470236224829)⟩,⟨powerIntervalFromScaled (23734545756217443/20000000000000000:ℚ) (12841448947139,12846140125510), powerIntervalFromScaled (622463771793162449/500000000000000000:ℚ) (13771754487195,13778192839306)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30771735410995,30932281400875), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31021934125638,31184954595786)⟩,⟨powerIntervalFromScaled (124423109654360759/100000000000000000:ℚ) (13760501266579,13766917922032), powerIntervalFromScaled (650912846675693731/500000000000000000:ℚ) (14700840488205,14709115572533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766)⟩,⟨powerIntervalFromScaled (80970024575910759/100000000000000000:ℚ) (7343139927553,7346447704203), powerIntervalFromScaled (430580009574693731/500000000000000000:ℚ) (8035817955886,8038380989138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30314190723372,30470236224829), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30579995121940,30738651222214)⟩,⟨powerIntervalFromScaled (119847662778130759/100000000000000000:ℚ) (13027599338304,13032632447726), powerIntervalFromScaled (628597677997093731/500000000000000000:ℚ) (13970453216459,13977276873931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31021934125638,31184954595786), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31273221249666,31438736460897)⟩,⟨powerIntervalFromScaled (1254377882826001519/1000000000000000000:ℚ) (13924739909890,13931474554293), powerIntervalFromScaled (1312462060202846313/1000000000000000000:ℚ) (14876631954512,14885264402996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579)⟩,⟨powerIntervalFromScaled (817886592935801519/1000000000000000000:ℚ) (7452006465371,7455203278026), powerIntervalFromScaled (869798867871046313/1000000000000000000:ℚ) (8154024345968,8156451383166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30579995121940,30738651222214), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30847046114550,31008335934725)⟩,⟨powerIntervalFromScaled (1210183982456201519/1000000000000000000:ℚ) (13213922926747,13219302182719), powerIntervalFromScaled (1269422007585646313/1000000000000000000:ℚ) (14169376310940,14176589851327)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31273221249666,31438736460897), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31525597433716,31693627700392)⟩,⟨powerIntervalFromScaled (1264466688240496973/1000000000000000000:ℚ) (14088648195964,14095703015857), powerIntervalFromScaled (20672514891761223/15625000000000000:ℚ) (15052125956860,15061118197100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825)⟩,⟨powerIntervalFromScaled (826013743501496973/1000000000000000000:ℚ) (7560585959118,7563669792421), powerIntervalFromScaled (27449341609875571/31250000000000000:ℚ) (8271965620607,8274254478962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30847046114550,31008335934725), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31115344504358,31279291231561)⟩,⟨powerIntervalFromScaled (1221849174728896973/1000000000000000000:ℚ) (13400403519493,13406133062826), powerIntervalFromScaled (40050228318425571/31250000000000000:ℚ) (14368507032813,14376114956166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31525597433716,31693627700392), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31779063326388,31949629016276)⟩,⟨powerIntervalFromScaled (1274497322228843977/1000000000000000000:ℚ) (14252209965847,14259587066022), powerIntervalFromScaled (666781082655394557/500000000000000000:ℚ) (15227305655704,15236660029753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380)⟩,⟨powerIntervalFromScaled (834081510842243977/1000000000000000000:ℚ) (7668862397770,7671831304826), powerIntervalFromScaled (443450003810594557/500000000000000000:ℚ) (8389625135293,8391773704156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31115344504358,31279291231561), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31384891091812,31551517979024)⟩,⟨powerIntervalFromScaled (1233472029293043977/1000000000000000000:ℚ) (13587025092352,13593108989414), powerIntervalFromScaled (646875530792794557/500000000000000000:ℚ) (14567828811793,14575835540889)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31779063326388,31949629016276), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32033619574261,32206741108394)⟩,⟨powerIntervalFromScaled (321117399016537943/250000000000000000:ℚ) (14415409226267,14423110630197), powerIntervalFromScaled (1050019915821421/781250000000000:ℚ) (15402154376907,15411873141686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666)⟩,⟨powerIntervalFromScaled (210522427537412943/250000000000000000:ℚ) (7776819981803,7779672083750), powerIntervalFromScaled (699501480998921/781250000000000:ℚ) (8506986454653,8508992695107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31384891091812,31551517979024), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31655686674676,31825017040547)⟩,⟨powerIntervalFromScaled (311263093152137943/250000000000000000:ℚ) (13773771786443,13780214029411), powerIntervalFromScaled (8161581784166993/6250000000000000:ℚ) (14767325241752,14775735122320)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32033619574261,32206741108394), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32289266821910,32464964674445)⟩,⟨powerIntervalFromScaled (647191661413596059/500000000000000000:ℚ) (14578230147053,14586257797323), powerIntervalFromScaled (677215365588582131/500000000000000000:ℚ) (15576655609217,15586740936923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669)⟩,⟨powerIntervalFromScaled (425019079193796059/500000000000000000:ℚ) (7884443118874,7887176604456), powerIntervalFromScaled (451882198549782131/500000000000000000:ℚ) (8624033348285,8625895292728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31655686674676,31825017040547), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31927732048048,32099789276710)⟩,⟨powerIntervalFromScaled (628295016434346059/500000000000000000:ℚ) (13960627904842,13967432411951), powerIntervalFromScaled (658956595701832131/500000000000000000:ℚ) (14966980077438,14975797378391)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32289266821910,32464964674445), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32546005711915,32724300409996)⟩,⟨powerIntervalFromScaled (1304238317353704749/1000000000000000000:ℚ) (14740657058643,14749012817386), powerIntervalFromScaled (682388840641313263/500000000000000000:ℚ) (15750793001803,15761246980327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953)⟩,⟨powerIntervalFromScaled (857926674259204749/1000000000000000000:ℚ) (7991716419678,7994329544808), powerIntervalFromScaled (456053657589163263/500000000000000000:ℚ) (8740749786749,8742465538473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31927732048048,32099789276710), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32201028004378,32375835545262)⟩,⟨powerIntervalFromScaled (1268084839967504749/1000000000000000000:ℚ) (14147577909343,14154748525145), powerIntervalFromScaled (664965597404613263/500000000000000000:ℚ) (15166777231314,15176006144986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32546005711915,32724300409996), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32803836884876,32984749008496)⟩,⟨powerIntervalFromScaled (65701719811090249/50000000000000000:ℚ) (14902674449662,14911360098995), powerIntervalFromScaled (137506614363999097/100000000000000000:ℚ) (15924550361889,15935374995235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684)⟩,⟨powerIntervalFromScaled (43287753908760249/50000000000000000:ℚ) (8098624693980,8101115781303), powerIntervalFromScaled (92039045505879097/100000000000000000:ℚ) (8857119937736,8858687670510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32201028004378,32375835545262), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32475575333489,32653156701142)⟩,⟨powerIntervalFromScaled (63976831273405249/50000000000000000:ℚ) (14334606417335,14342146912953), powerIntervalFromScaled (134190691290459097/100000000000000000:ℚ) (15366700770519,15376345412897)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32803836884876,32984749008496), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33062760979429,33246311161291)⟩,⟨powerIntervalFromScaled (330942844427779751/250000000000000000:ℚ) (15064266964587,15073284207049), powerIntervalFromScaled (692647960582333191/500000000000000000:ℚ) (16097911652452,16109108861152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640)⟩,⟨powerIntervalFromScaled (218380798055754751/250000000000000000:ℚ) (8205152946803,8207520385256), powerIntervalFromScaled (464306811849783191/500000000000000000:ℚ) (8973128162370,8974546120006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32475575333489,32653156701142), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32751374822596,32931753596501)⟩,⟨powerIntervalFromScaled (322736305643104751/250000000000000000:ℚ) (14521698198795,14529612272182), powerIntervalFromScaled (676920082342833191/500000000000000000:ℚ) (15566734913915,15576799324880)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33062760979429,33246311161291), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33322778632253,33508987557640)⟩,⟨powerIntervalFromScaled (133344908177503411/100000000000000000:ℚ) (15225419401497,15234769860488), powerIntervalFromScaled (1395466818583392647/1000000000000000000:ℚ) (16270860990008,16282432611550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233)⟩,⟨powerIntervalFromScaled (88123084013713411/100000000000000000:ℚ) (8311286374782,8313528619148), powerIntervalFromScaled (936776629842692647/1000000000000000000:ℚ) (9088759011681,9090025507607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32751374822596,32931753596501), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33028427256323,33211627080716)⟩,⟨powerIntervalFromScaled (130231046609173411/100000000000000000:ℚ) (14708838173387,14717129449586), powerIntervalFromScaled (1365730770890992647/1000000000000000000:ℚ) (15766864029252,15777352172820)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33322778632253,33508987557640), powerIntervalFromScaled (1440852581/822319104:ℚ) (33583890478090,33772778884723)⟩,⟨powerIntervalFromScaled (53722693200383913/40000000000000000:ℚ) (15386116709855,15395801930078), powerIntervalFromScaled (70278932120043587/50000000000000000:ℚ) (16443382642439,16455330431690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523)⟩,⟨powerIntervalFromScaled (35555113890763913/40000000000000000:ℚ) (8417010362638,8419125933097), powerIntervalFromScaled (47243964199043587/50000000000000000:ℚ) (9203997223189,9205110640013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33028427256323,33211627080716), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33306733416723,33492778000416)⟩,⟨powerIntervalFromScaled (52545287696663913/40000000000000000:ℚ) (14896011407636,14904683439045), powerIntervalFromScaled (68878927698508587/50000000000000000:ℚ) (15967072630420,15977988394983)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33583890478090,33772778884723), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33846097149754,34037685827660)⟩,⟨powerIntervalFromScaled (169078243203302939/125000000000000000:ℚ) (15546343988415,15556365436323), powerIntervalFromScaled (1415631200869303023/1000000000000000000:ℚ) (16615461026921,16627786656552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238)⟩,⟨powerIntervalFromScaled (112058005069940439/125000000000000000:ℚ) (8522310479816,8524297961492), powerIntervalFromScaled (952921398327103023/1000000000000000000:ℚ) (9318827717640,9319786506712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33306733416723,33492778000416), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33586294083299,33775207199500)⟩,⟨powerIntervalFromScaled (165613779936215439/125000000000000000:ℚ) (15083203112236,15092259378869), powerIntervalFromScaled (1389383338053303023/1000000000000000000:ℚ) (16167345374796,16178692573372)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33846097149754,34037685827660), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34373797492258,34570849291351)⟩,⟨powerIntervalFromScaled (269046673383931129/200000000000000000:ℚ) (15422379225293,15432140327422), powerIntervalFromScaled (1452338326140356849/1000000000000000000:ℚ) (17248582867737,17262320922720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274)⟩,⟨powerIntervalFromScaled (177419572401251129/200000000000000000:ℚ) (8392363361575,8394508636806), powerIntervalFromScaled (985603827732656849/1000000000000000000:ℚ) (9790092999402,9790395880446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33586294083299,33775207199500), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34149182040322,34343903797875)⟩,⟨powerIntervalFromScaled (263850612054831129/200000000000000000:ℚ) (14989213734645,14998076648274), powerIntervalFromScaled (1429643776792756849/1000000000000000000:ℚ) (16856267089162,16869125840986)⟩⟩])

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34373797492258,34570849291351), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34905884684210,35108483388951)⟩,⟨powerIntervalFromScaled (1363711108415888091/1000000000000000000:ℚ) (15732814547487,15743230334453), powerIntervalFromScaled (1472369013957057179/1000000000000000000:ℚ) (17597205493793,17611735892179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090)⟩,⟨powerIntervalFromScaled (901624885937088091/1000000000000000000:ℚ) (8594181932763,8596080899244), powerIntervalFromScaled (1001604768770957179/1000000000000000000:ℚ) (10023451601318,10023485891423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34149182040322,34343903797875), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34717097313029,34917723573142)⟩,⟨powerIntervalFromScaled (1341249563222288091/1000000000000000000:ℚ) (15355705518111,15365327197163), powerIntervalFromScaled (1453293032376157179/1000000000000000000:ℚ) (17265148982916,17278924457297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34905884684210,35108483388951), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35442363720025,35650593528567)⟩,⟨powerIntervalFromScaled (690973314044942527/500000000000000000:ℚ) (16041086899978,16052161682612), powerIntervalFromScaled (373039977881019357/250000000000000000:ℚ) (17943808096763,17959136270708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125)⟩,⟨powerIntervalFromScaled (457952510889992527/500000000000000000:ℚ) (8794043447782,8795691690017), powerIntervalFromScaled (254340224844969357/250000000000000000:ℚ) (10254624499057,10255001067213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34717097313029,34917723573142), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35290046047356,35496673180125)⟩,⟨powerIntervalFromScaled (681533945485892527/500000000000000000:ℚ) (15721975423545,15732368199531), powerIntervalFromScaled (369191969169969357/250000000000000000:ℚ) (17674059351921,17688765789501)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35442363720025,35650593528567), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35983239564477,36197185086592)⟩,⟨powerIntervalFromScaled (139993859179348831/100000000000000000:ℚ) (16347084805352,16358822297493), powerIntervalFromScaled (377927388972297973/250000000000000000:ℚ) (18288271943231,18304402680745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006)⟩,⟨powerIntervalFromScaled (92993696412058831/100000000000000000:ℚ) (8991841744747,8993235336427), powerIntervalFromScaled (258217696732647973/250000000000000000:ℚ) (10483801820546,10484525237161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35290046047356,35496673180125), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35868034350092,36080759231767)⟩,⟨powerIntervalFromScaled (138470682452658831/100000000000000000:ℚ) (16087912331748,16099087976100), powerIntervalFromScaled (375016742601672973/250000000000000000:ℚ) (18082881213905,18098532258416)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35983239564477,36197185086592), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36528517153079,36748263408108)⟩,⟨powerIntervalFromScaled (1417685687909706231/1000000000000000000:ℚ) (16650698955385,16663102281203), powerIntervalFromScaled (306203301784044949/200000000000000000:ℚ) (18630480465118,18647417917100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041)⟩,⟨powerIntervalFromScaled (943719429690506231/1000000000000000000:ℚ) (9187473288562,9188608784973), powerIntervalFromScaled (209626604642704949/200000000000000000:ℚ) (10710873389811,10711947696126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35868034350092,36080759231767), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36451068289421,36669988299698)⟩,⟨powerIntervalFromScaled (1406165166471206231/1000000000000000000:ℚ) (16453407151974,16465376880463), powerIntervalFromScaled (304637799615844949/200000000000000000:ℚ) (18491499601773,18508108304154)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36528517153079,36748263408108), powerIntervalFromScaled (31425341301/17131648000:ℚ) (37078201392461,37303833807288)⟩,⟨powerIntervalFromScaled (22424791041038723/15625000000000000:ℚ) (16951822159357,16964893860715), powerIntervalFromScaled (775039678249233809/500000000000000000:ℚ) (18970319208936,18988066896261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699)⟩,⟨powerIntervalFromScaled (14957049322651223/15625000000000000:ℚ) (9380837093499,9381711523863), powerIntervalFromScaled (531573111819783809/500000000000000000:ℚ) (10935731533867,10937160249381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36451068289421,36669988299698), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37039153895451,37264366914806)⟩,⟨powerIntervalFromScaled (11151888595786549/7812500000000000:ℚ) (16818352756829,16831127234015), powerIntervalFromScaled (773066333625133809/500000000000000000:ℚ) (18899801500522,18917380323091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (37078201392461,37303833807288), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (726220069622937231/500000000000000000:ℚ) (17250349295366,17264091339232), powerIntervalFromScaled (1568896707750102483/1000000000000000000:ℚ) (19307675787893,19326236608556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (485265451951337231/500000000000000000:ℚ) (9571834651284,9572445511023), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37039153895451,37264366914806), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (724267694772437231/500000000000000000:ℚ) (17182643921131,17196233264852), powerIntervalFromScaled (1568896707750102483/1000000000000000000:ℚ) (19307675787893,19326236608556)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T9Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T9Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T9Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T9Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T9Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T9Pack4Fast.wy smallRowParametersB6T9Pack4Fast.wz smallRowParametersB6T9Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T10Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(6511587273129/8000000000000:ℚ),(3860547273129/8000000000000:ℚ),(112917/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (2444473/151161600:ℚ) (1297101521,1351719353)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113013914307559511/200000000000000000:ℚ) (4338446963603,4343733535286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (747574441/6424368000:ℚ) (93937317676,95979816364)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (12240313/401523000:ℚ) (5134026995,5316396056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113013914307559511/200000000000000000:ℚ) (4338446963603,4343733535286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (2444473/151161600:ℚ) (1297101521,1351719353), powerIntervalFromScaled (559686231/2141456000:ℚ) (543752121204,551097713949)⟩,⟨powerIntervalFromScaled (93358057383952221/200000000000000000:ℚ) (3280480523130,3285817075986), powerIntervalFromScaled (175395107813375673/200000000000000000:ℚ) (8252637991530,8254949662692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (93937317676,95979816364), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (84019612414872221/200000000000000000:ℚ) (2811745392011,2816952747576), powerIntervalFromScaled (173542303490275673/200000000000000000:ℚ) (8125412858643,8127873043613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5134026995,5316396056), powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929)⟩,⟨powerIntervalFromScaled (90583788304352221/200000000000000000:ℚ) (3138851052166,3144159560208), powerIntervalFromScaled (175318369303895673/200000000000000000:ℚ) (8247356239350,8249674133210)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (543752121204,551097713949), powerIntervalFromScaled (663312269/2055797760:ℚ) (858935757374,868706970531)⟩,⟨powerIntervalFromScaled (788491597388088151/1000000000000000000:ℚ) (7063467238231,7067049210862), powerIntervalFromScaled (110720865947234323/125000000000000000:ℚ) (8373949204583,8376116603919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410)⟩,⟨powerIntervalFromScaled (733455628100188151/1000000000000000000:ℚ) (6353995779675,6358199387437), powerIntervalFromScaled (104926409048309323/125000000000000000:ℚ) (7740659141298,7743550612276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1055900582963,1066896923247)⟩,⟨powerIntervalFromScaled (768672602116488151/1000000000000000000:ℚ) (6805247153127,6809067975848), powerIntervalFromScaled (109001211877259323/125000000000000000:ℚ) (8184363021799,8186754750460)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (858935757374,868706970531), powerIntervalFromScaled (12105316877/34263296000:ℚ) (1045873219078,1056811601473)⟩,⟨powerIntervalFromScaled (832904135392709201/1000000000000000000:ℚ) (7653030652588,7656016503462), powerIntervalFromScaled (882108766521664319/1000000000000000000:ℚ) (8323402677531,8325630503585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410), powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391)⟩,⟨powerIntervalFromScaled (773928409800909201/1000000000000000000:ℚ) (6873427828572,6877186950372), powerIntervalFromScaled (827372695853464319/1000000000000000000:ℚ) (7578790136397,7581854804606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1055900582963,1066896923247), powerIntervalFromScaled (497627963/1284873600:ℚ) (1276604245168,1288771253943)⟩,⟨powerIntervalFromScaled (809708170145709201/1000000000000000000:ℚ) (7343245065018,7346552735634), powerIntervalFromScaled (862412283962764319/1000000000000000000:ℚ) (8052918970020,8055462484447)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (12105316877/34263296000:ℚ) (1045873219078,1056811601473), powerIntervalFromScaled (75782238443/205579776000:ℚ) (1146816356309,1158318540741)⟩,⟨powerIntervalFromScaled (425362772546549379/500000000000000000:ℚ) (7893772403390,7896495505528), powerIntervalFromScaled (17528871636169881/20000000000000000:ℚ) (8245315575601,8247635872351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1753031048181,1767154205265)⟩,⟨powerIntervalFromScaled (394920989320349379/500000000000000000:ℚ) (7081171698075,7084736784677), powerIntervalFromScaled (16354867981947881/20000000000000000:ℚ) (7450097842189,7453296620294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1276604245168,1288771253943), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1395461181564,1408183180522)⟩,⟨powerIntervalFromScaled (412869540557499379/500000000000000000:ℚ) (7556908335571,7559996032876), powerIntervalFromScaled (17067409583989881/20000000000000000:ℚ) (7929702268245,7932385230758)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (75782238443/205579776000:ℚ) (1146816356309,1158318540741), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1252791137070,1264840937561)⟩,⟨powerIntervalFromScaled (853161703960191451/1000000000000000000:ℚ) (7926864303530,7929550445162), powerIntervalFromScaled (175756415261331719/200000000000000000:ℚ) (8277520406554,8279802696302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1753031048181,1767154205265), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527)⟩,⟨powerIntervalFromScaled (790413008063591451/1000000000000000000:ℚ) (7088662518671,7092220441309), powerIntervalFromScaled (163632121423891719/200000000000000000:ℚ) (7455659217363,7458852266526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1395461181564,1408183180522), powerIntervalFromScaled (674132563/1606092000:ℚ) (1520041706753,1533295126769)⟩,⟨powerIntervalFromScaled (826316285039391451/1000000000000000000:ℚ) (7564637529064,7567717102452), powerIntervalFromScaled (170783518756231719/200000000000000000:ℚ) (7937140938851,7939815561467)⟩⟩])))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1252791137070,1264840937561), powerIntervalFromScaled (5472194187/13705318400:ℚ) (1363832529978,1376411591104)⟩,⟨powerIntervalFromScaled (854499544508382913/1000000000000000000:ℚ) (7945055670161,7947721407993), powerIntervalFromScaled (880025774222850771/1000000000000000000:ℚ) (8294664302627,8296926285273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2007204454923,2022113253807)⟩,⟨powerIntervalFromScaled (789929378238082913/1000000000000000000:ℚ) (7082318052206,7085882043222), powerIntervalFromScaled (817524966582250771/1000000000000000000:ℚ) (7447186664652,7450388439237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1520041706753,1533295126769), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1650384300998,1664143153241)⟩,⟨powerIntervalFromScaled (825726388294682913/1000000000000000000:ℚ) (7556738397285,7559826273078), powerIntervalFromScaled (853300717254550771/1000000000000000000:ℚ) (7928753930668,7931437955684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (5472194187/13705318400:ℚ) (1363832529978,1376411591104), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1479974363266,1493062218228)⟩,⟨powerIntervalFromScaled (427369879863912257/500000000000000000:ℚ) (7948323408090,7950985474329), powerIntervalFromScaled (880175444852079593/1000000000000000000:ℚ) (8296728211106,8298987745550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2007204454923,2022113253807), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366)⟩,⟨powerIntervalFromScaled (394196340957012257/500000000000000000:ℚ) (7062170937334,7065754143802), powerIntervalFromScaled (815838252357579593/1000000000000000000:ℚ) (7424718970030,7427943814840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1650384300998,1664143153241), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1786526229052,1800762167916)⟩,⟨powerIntervalFromScaled (411984882379512257/500000000000000000:ℚ) (7533231449004,7536343960629), powerIntervalFromScaled (851520267750079593/1000000000000000000:ℚ) (7904562813227,7907273885665)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1479974363266,1493062218228), powerIntervalFromScaled (88383587167/205579776000:ℚ) (1601249403703,1614823528777)⟩,⟨powerIntervalFromScaled (426941640550690517/500000000000000000:ℚ) (7936674352468,7939349498499), powerIntervalFromScaled (879232128455854017/1000000000000000000:ℚ) (8283722905777,8285997854573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2280022667827,2295609273269)⟩,⟨powerIntervalFromScaled (392902353326090517/500000000000000000:ℚ) (7028281936062,7031897275387), powerIntervalFromScaled (813102459938954017/1000000000000000000:ℚ) (7388322859189,7391584865850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1786526229052,1800762167916), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1928503621735,1943186003951)⟩,⟨powerIntervalFromScaled (410523516791990517/500000000000000000:ℚ) (7494171176602,7497324387840), powerIntervalFromScaled (848576941877254017/1000000000000000000:ℚ) (7864622938428,7867378430371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (88383587167/205579776000:ℚ) (1601249403703,1614823528777), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1727689427386,1741725293095)⟩,⟨powerIntervalFromScaled (851931283096976577/1000000000000000000:ℚ) (7910145236377,7912850076822), powerIntervalFromScaled (109649642711814613/125000000000000000:ℚ) (8255688968668,8257997043075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2280022667827,2295609273269), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836)⟩,⟨powerIntervalFromScaled (782167443022876577/1000000000000000000:ℚ) (6980740018510,6984400034582), powerIntervalFromScaled (101164976910264613/125000000000000000:ℚ) (7338093094647,7341405958603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1928503621735,1943186003951), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2076351549351,2091447489639)⟩,⟨powerIntervalFromScaled (816959063442576577/1000000000000000000:ℚ) (7439646218435,7442855746708), powerIntervalFromScaled (105558964986414613/125000000000000000:ℚ) (7809023601158,7811840436149)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549)⟩ ![
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1727689427386,1741725293095), powerIntervalFromScaled (94684261529/205579776000:ℚ) (1859325283471,1873796402786)⟩,⟨powerIntervalFromScaled (424442594909521109/500000000000000000:ℚ) (7868802750060,7871553607203), powerIntervalFromScaled (87407208570983707/100000000000000000:ℚ) (8212696862187,8215055467616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2571672858341,2587817355642)⟩,⟨powerIntervalFromScaled (388741547266721109/500000000000000000:ℚ) (6919662537482,6923379257355), powerIntervalFromScaled (80449278676893707/100000000000000000:ℚ) (7274152660004,7277529538100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2076351549351,2091447489639), powerIntervalFromScaled (6435012689/12848736000:ℚ) (2230104087991,2245578511566)⟩,⟨powerIntervalFromScaled (405853489470521109/500000000000000000:ℚ) (7369779635994,7373060475651), powerIntervalFromScaled (83920587351333707/100000000000000000:ℚ) (7737888310963,7740782788463)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (94684261529/205579776000:ℚ) (1859325283471,1873796402786), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1996186951793,2011064925623)⟩,⟨powerIntervalFromScaled (844746684004372819/1000000000000000000:ℚ) (7812743693347,7815556441896), powerIntervalFromScaled (86985885710886269/100000000000000000:ℚ) (8154847093854,8157273175693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2571672858341,2587817355642), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339)⟩,⟨powerIntervalFromScaled (771754089532772819/1000000000000000000:ℚ) (6845195496018,6848980287106), powerIntervalFromScaled (79862409962186269/100000000000000000:ℚ) (7196653035009,7200106403673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435012689/12848736000:ℚ) (2230104087991,2245578511566), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2389794379643,2405610071847)⟩,⟨powerIntervalFromScaled (805292169381972819/1000000000000000000:ℚ) (7284729310403,7288095655984), powerIntervalFromScaled (83278097665686269/100000000000000000:ℚ) (7651375179510,7654362799389)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1996186951793,2011064925623), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2285703606661,2301302656857)⟩,⟨powerIntervalFromScaled (164948653697127291/200000000000000000:ℚ) (7543579537275,7546681217008), powerIntervalFromScaled (872388699384930903/1000000000000000000:ℚ) (8189567591211,8191953246249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859)⟩,⟨powerIntervalFromScaled (149743154497087291/200000000000000000:ℚ) (6548327623302,6552371922540), powerIntervalFromScaled (799545790373230903/1000000000000000000:ℚ) (7208807132006,7212248584878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2389794379643,2405610071847), powerIntervalFromScaled (882523/1606092:ℚ) (2727116442618,2743494701224)⟩,⟨powerIntervalFromScaled (156104812809787291/200000000000000000:ℚ) (6959293271239,6962973287333), powerIntervalFromScaled (833027956599930903/1000000000000000000:ℚ) (7654695144712,7657679216417)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2285703606661,2301302656857), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2928680597530,2945301392325)⟩,⟨powerIntervalFromScaled (155339991025228469/200000000000000000:ℚ) (6909468057501,6913194165534), powerIntervalFromScaled (10866164073661213/12500000000000000:ℚ) (8147089177161,8149524262530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644)⟩,⟨powerIntervalFromScaled (139041067678848469/200000000000000000:ℚ) (5875127697338,5879686324262), powerIntervalFromScaled (9917235564722463/12500000000000000:ℚ) (7127608948399,7131129438424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2727116442618,2743494701224), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3474380028872,3491347625753)⟩,⟨powerIntervalFromScaled (144419066356668469/200000000000000000:ℚ) (6210535454456,6214851125038), powerIntervalFromScaled (10314398028714963/12500000000000000:ℚ) (7549047333832,7552143281780)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2928680597530,2945301392325), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3658289479495,3675281525914)⟩,⟨powerIntervalFromScaled (145966368551306097/200000000000000000:ℚ) (6308121268135,6312361228872), powerIntervalFromScaled (205612167792402149/250000000000000000:ℚ) (7512895070545,7516028808971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959)⟩,⟨powerIntervalFromScaled (128741037550406097/200000000000000000:ℚ) (5249478727215,5254414633909), powerIntervalFromScaled (185247714179702149/250000000000000000:ℚ) (6449722359882,6453848559450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3474380028872,3491347625753), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4319993791807,4336735389064)⟩,⟨powerIntervalFromScaled (132737291288306097/200000000000000000:ℚ) (5489570887262,5494374200514), powerIntervalFromScaled (191969682008852149/250000000000000000:ℚ) (6794967378423,6798797417851)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3658289479495,3675281525914), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5383384509277,5398769385932)⟩,⟨powerIntervalFromScaled (575179803643827943/1000000000000000000:ℚ) (4452476174802,4457733035905), powerIntervalFromScaled (380930526025362769/500000000000000000:ℚ) (6717205416910,6721104440204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (337846119272612769/500000000000000000:ℚ) (5635455058166,5640170285860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4319993791807,4336735389064), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (347845310409762769/500000000000000000:ℚ) (5881128402208,5885682922987)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5383384509277,5398769385932), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15972804586672,16007472264375)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (841679254631111849/1000000000000000000:ℚ) (7771275076832,7774133231556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (748725419764111849/1000000000000000000:ℚ) (6548451062436,6552495257784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (748725419764111849/1000000000000000000:ℚ) (6548451062436,6552495257784)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15972804586672,16007472264375), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19573948631519,19634905138609)⟩,⟨powerIntervalFromScaled (6099779295564209/100000000000000000:ℚ) (167093496962,168093547915), powerIntervalFromScaled (117043152615975673/200000000000000000:ℚ) (4566589236352,4571812102314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412)⟩,⟨powerIntervalFromScaled (14157744160954209/100000000000000000:ℚ) (572711303233,575104920265), powerIntervalFromScaled (130573229352035673/200000000000000000:ℚ) (5359133666048,5364010957287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22570727118519,22655953002134)⟩,⟨powerIntervalFromScaled (30914506694874209/100000000000000000:ℚ) (1795255881615,1799757870993), powerIntervalFromScaled (177464109886475673/200000000000000000:ℚ) (8395445605519,8397587171766)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19573948631519,19634905138609), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23570834104364,23664585903839)⟩,⟨powerIntervalFromScaled (44782984293312221/200000000000000000:ℚ) (1119942051800,1123523421071), powerIntervalFromScaled (16641836382335139/20000000000000000:ℚ) (7642113764794,7645111271606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757)⟩,⟨powerIntervalFromScaled (58207846168292221/200000000000000000:ℚ) (1643542533884,1647876237002), powerIntervalFromScaled (17635814544171139/20000000000000000:ℚ) (8319012757023,8321245810020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22570727118519,22655953002134), powerIntervalFromScaled (79676453/50190375:ℚ) (27135175289076,27260870952637)⟩,⟨powerIntervalFromScaled (104718554033312221/200000000000000000:ℚ) (3880593077485,3885953712638), powerIntervalFromScaled (23834406479931139/20000000000000000:ℚ) (12920452722714,12925288540519)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23570834104364,23664585903839), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25719410634583,25832139003138)⟩,⟨powerIntervalFromScaled (509267880698601519/1000000000000000000:ℚ) (3726260996367,3731629278744), powerIntervalFromScaled (170294840660299511/200000000000000000:ℚ) (7903937242187,7906649012630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252)⟩,⟨powerIntervalFromScaled (558539409351701519/1000000000000000000:ℚ) (4265295348983,4270598686776), powerIntervalFromScaled (178098144782579511/200000000000000000:ℚ) (8439363196003,8441451735730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27135175289076,27260870952637), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29587340545513,29736303205445)⟩,⟨powerIntervalFromScaled (865701999169801519/1000000000000000000:ℚ) (8097898310146,8100390233617), powerIntervalFromScaled (248378124706439511/200000000000000000:ℚ) (13722705075915,13729048957437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25719410634583,25832139003138), powerIntervalFromScaled (41369943763/25697472000:ℚ) (27968951294339,28102446386371)⟩,⟨powerIntervalFromScaled (59911404729043411/100000000000000000:ℚ) (4726118890465,4731287285179), powerIntervalFromScaled (30122588177206821/31250000000000000:ℚ) (9476640838449,9477383763430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176)⟩,⟨powerIntervalFromScaled (63777995053253411/100000000000000000:ℚ) (5178937932923,5183909786427), powerIntervalFromScaled (15485984157048723/15625000000000000:ℚ) (9870108473295,9870296663070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29587340545513,29736303205445), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32153781982766,32328113285537)⟩,⟨powerIntervalFromScaled (98590703838343411/100000000000000000:ℚ) (9794499493009,9794796082653), powerIntervalFromScaled (43327797237100571/31250000000000000:ℚ) (16118177652333,16129418594184)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (27968951294339,28102446386371), powerIntervalFromScaled (56210037411/34263296000:ℚ) (29131780580929,29276346430368)⟩,⟨powerIntervalFromScaled (151503756275631129/200000000000000000:ℚ) (6661269709819,6665217544345), powerIntervalFromScaled (47796769848268587/50000000000000000:ℚ) (9361979452523,9362879600520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066)⟩,⟨powerIntervalFromScaled (156888914887511129/200000000000000000:ℚ) (7010491978528,7014124090708), powerIntervalFromScaled (48838051576758587/50000000000000000:ℚ) (9661859047217,9662343744726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32153781982766,32328113285537), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33480077918819,33667899879027)⟩,⟨powerIntervalFromScaled (235200370044171129/200000000000000000:ℚ) (12672260449895,12676644277247), powerIntervalFromScaled (69754537091563587/50000000000000000:ℚ) (16264455681295,16276013388019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (56210037411/34263296000:ℚ) (29131780580929,29276346430368), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30320085260519,30476188537409)⟩,⟨powerIntervalFromScaled (402268108880892527/500000000000000000:ℚ) (7274727171566,7278103478122), powerIntervalFromScaled (1009139528802857179/1000000000000000000:ℚ) (10133793634572,10133990336896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351)⟩,⟨powerIntervalFromScaled (412581590913342527/500000000000000000:ℚ) (7549199104562,7552294893329), powerIntervalFromScaled (1023317865097057179/1000000000000000000:ℚ) (10342456801641,10342965423247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33480077918819,33667899879027), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34835206062049,35037065757963)⟩,⟨powerIntervalFromScaled (619682975775392527/500000000000000000:ℚ) (13681971051660,13688236673218), powerIntervalFromScaled (1465227250858257179/1000000000000000000:ℚ) (17472654864156,17486901014798)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30320085260519,30476188537409), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31533940894755,31702054469947)⟩,⟨powerIntervalFromScaled (851370257513906231/1000000000000000000:ℚ) (7902525680243,7905239025425), powerIntervalFromScaled (265549123556172973/250000000000000000:ℚ) (10921463476709,10922869501251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613)⟩,⟨powerIntervalFromScaled (865410816836806231/1000000000000000000:ℚ) (8093913859665,8096410367991), powerIntervalFromScaled (267358349622822973/250000000000000000:ℚ) (11030333606686,11031913458209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34835206062049,35037065757963), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36219251282124,36435702815770)⟩,⟨powerIntervalFromScaled (1302882337666906231/1000000000000000000:ℚ) (14718274561919,14726584950929), powerIntervalFromScaled (383890332201747973/250000000000000000:ℚ) (18711326212070,18728455598024)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31533940894755,31702054469947), powerIntervalFromScaled (353011910371/205579776000:ℚ) (32150473615918,32324771582633)⟩,⟨powerIntervalFromScaled (14620765637407473/15625000000000000:ℚ) (9073892915454,9075179004674), powerIntervalFromScaled (526086567016483809/500000000000000000:ℚ) (10771238579426,10772407357999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645)⟩,⟨powerIntervalFromScaled (14732723714244973/15625000000000000:ℚ) (9175724001965,9176875171666), powerIntervalFromScaled (527914301417083809/500000000000000000:ℚ) (10825948785164,10827203613439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36219251282124,36435702815770), powerIntervalFromScaled (23523028523/12848736000:ℚ) (36922143964404,37146101375386)⟩,⟨powerIntervalFromScaled (43883126235343071/31250000000000000:ℚ) (16420852929572,16432751443846), powerIntervalFromScaled (767153056654133809/500000000000000000:ℚ) (18688986714208,18706063013267)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (353011910371/205579776000:ℚ) (32150473615918,32324771582633), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (479833680795787231/500000000000000000:ℚ) (9415497715884,9416324732953), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (481643177858087231/500000000000000000:ℚ) (9467488032070,9468243581852), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (36922143964404,37146101375386), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (718417198220087231/500000000000000000:ℚ) (16980261461212,16993396693501), powerIntervalFromScaled (1568896707750102483/1000000000000000000:ℚ) (19307675787893,19326236608556)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T10Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T10Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1498227401988,1511391296026)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (461763727/1070728000:ℚ) (1612082342736,1625697787190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1498227401988,1511391296026), powerIntervalFromScaled (772306339/1511616000:ℚ) (2328710058129,2344401215009)⟩,⟨powerIntervalFromScaled (57491987362752221/200000000000000000:ℚ) (1614056303731,1618354982638), powerIntervalFromScaled (11423809770681139/20000000000000000:ℚ) (4407370523436,4412639652062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432), powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117)⟩,⟨powerIntervalFromScaled (74006536300592221/200000000000000000:ℚ) (2335345992261,2340304561853), powerIntervalFromScaled (12769837117001139/20000000000000000:ℚ) (5187397294541,5192364910778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1612082342736,1625697787190), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2546297956460,2562400244073)⟩,⟨powerIntervalFromScaled (53132006781472221/200000000000000000:ℚ) (1438171196731,1442244094160), powerIntervalFromScaled (11196099889185139/20000000000000000:ℚ) (4279441803732,4284742040903)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2328710058129,2344401215009), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2818533296529,2835029779472)⟩,⟨powerIntervalFromScaled (43559435634124209/100000000000000000:ℚ) (2964767837962,2970029054823), powerIntervalFromScaled (571258408866159183/1000000000000000000:ℚ) (4408137255600,4413406181298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1928927979369,1943611621701)⟩,⟨powerIntervalFromScaled (52473617211834209/100000000000000000:ℚ) (3892996916443,3898356543562), powerIntervalFromScaled (653581419922259183/1000000000000000000:ℚ) (5367725498642,5372598058130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2546297956460,2562400244073), powerIntervalFromScaled (499341369/856582400:ℚ) (3100370741247,3117147446976)⟩,⟨powerIntervalFromScaled (40738258959084209/100000000000000000:ℚ) (2688116272844,2693271267351), powerIntervalFromScaled (549499619033059183/1000000000000000000:ℚ) (4164682813529,4170006216660)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2818533296529,2835029779472), powerIntervalFromScaled (51813019/85658240:ℚ) (3359103306515,3376032842979)⟩,⟨powerIntervalFromScaled (232329556430828563/500000000000000000:ℚ) (3258592411119,3263925222360), powerIntervalFromScaled (119050383913215673/200000000000000000:ℚ) (4681614197911,4686798589805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1928927979369,1943611621701), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (279867308155078563/500000000000000000:ℚ) (4278654741833,4283955153306), powerIntervalFromScaled (136842490256415673/200000000000000000:ℚ) (5739717238443,5744366131075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3100370741247,3117147446976), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (214598909028328563/500000000000000000:ℚ) (2901292636342,2906532944500), powerIntervalFromScaled (113413635018855673/200000000000000000:ℚ) (4360914091547,4366195151444)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3359103306515,3376032842979), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3648639830093,3665631672035)⟩,⟨powerIntervalFromScaled (508799127237688151/1000000000000000000:ℚ) (3721244364362,3726612740942), powerIntervalFromScaled (286971168876995103/500000000000000000:ℚ) (4438469078325,4443729820615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2671381372478,2687680642455)⟩,⟨powerIntervalFromScaled (606594230195688151/1000000000000000000:ℚ) (4812693644568,4817829174985), powerIntervalFromScaled (334455152359545103/500000000000000000:ℚ) (5552897866941,5557663628386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4042767079981,4059674942355)⟩,⟨powerIntervalFromScaled (469394800205688151/1000000000000000000:ℚ) (3307292915555,3312633761653), powerIntervalFromScaled (269243592742545103/500000000000000000:ℚ) (4043146955024,4048489861586)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785)⟩ ![
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3648639830093,3665631672035), powerIntervalFromScaled (43865113137/68526592000:ℚ) (3798257993319,3815239969801)⟩,⟨powerIntervalFromScaled (131667970100625783/250000000000000000:ℚ) (3914024373051,3919382159755), powerIntervalFromScaled (28021945530096559/50000000000000000:ℚ) (4286533159936,4291831817153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2671381372478,2687680642455), powerIntervalFromScaled (9540977249/17131648000:ℚ) (2807840070852,2824323440077)⟩,⟨powerIntervalFromScaled (156440883343725783/250000000000000000:ℚ) (5036811957498,5041851963376), powerIntervalFromScaled (32908237818171559/50000000000000000:ℚ) (5422883587069,5427725293505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4042767079981,4059674942355), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4212985157287,4229800940132)⟩,⟨powerIntervalFromScaled (121303945842350783/250000000000000000:ℚ) (3471637885511,3476998213230), powerIntervalFromScaled (26051309280656559/50000000000000000:ℚ) (3852795953324,3858158637255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (43865113137/68526592000:ℚ) (3798257993319,3815239969801), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3951123086663,3968066938416)⟩,⟨powerIntervalFromScaled (105377554315030467/200000000000000000:ℚ) (3916371803942,3921729374950), powerIntervalFromScaled (70039542545796823/125000000000000000:ℚ) (4285161727958,4290460692065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9540977249/17131648000:ℚ) (2807840070852,2824323440077), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083)⟩,⟨powerIntervalFromScaled (125446658361690467/200000000000000000:ℚ) (5054128482228,5059160493948), powerIntervalFromScaled (82419766576634323/125000000000000000:ℚ) (5437274507271,5442108029207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4212985157287,4229800940132), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4386994240499,4403683155066)⟩,⟨powerIntervalFromScaled (96665229982030467/200000000000000000:ℚ) (3451876452206,3457235048424), powerIntervalFromScaled (64855452996196823/125000000000000000:ℚ) (3829207760672,3834571953867)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3951123086663,3968066938416), powerIntervalFromScaled (27284947057/41115955200:ℚ) (4107245162786,4124121956017)⟩,⟨powerIntervalFromScaled (526173099938309201/1000000000000000000:ℚ) (3908602729929,3913961006955), powerIntervalFromScaled (559261732578908349/1000000000000000000:ℚ) (4273367516398,4278669093298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3091788671202,3108558645576)⟩,⟨powerIntervalFromScaled (627729430982409201/1000000000000000000:ℚ) (5059978181346,5065007473000), powerIntervalFromScaled (659576925507308349/1000000000000000000:ℚ) (5439914239000,5444746253621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4386994240499,4403683155066), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4564806369356,4581332813649)⟩,⟨powerIntervalFromScaled (480452014175109201/1000000000000000000:ℚ) (3421887817798,3427243470912), powerIntervalFromScaled (515674617195308349/1000000000000000000:ℚ) (3795040212900,3800406216169)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (27284947057/41115955200:ℚ) (4107245162786,4124121956017), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4266634125100,4283414259837)⟩,⟨powerIntervalFromScaled (524530345116908079/1000000000000000000:ℚ) (3890763142103,3896122955016), powerIntervalFromScaled (557277825980464319/1000000000000000000:ℚ) (4251208386685,4256514744084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3091788671202,3108558645576), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359)⟩,⟨powerIntervalFromScaled (627254066964708079/1000000000000000000:ℚ) (5054373387502,5059405285540), powerIntervalFromScaled (658823475138864319/1000000000000000000:ℚ) (5430825582239,5435662778723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4564806369356,4581332813649), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4746433400319,4762760969433)⟩,⟨powerIntervalFromScaled (476595674157308079/1000000000000000000:ℚ) (3381781243091,3387132360408), powerIntervalFromScaled (511521705323464319/1000000000000000000:ℚ) (3750411420844,3755779112123)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4266634125100,4283414259837), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4429299732565,4445952950766)⟩,⟨powerIntervalFromScaled (260981052045299379/500000000000000000:ℚ) (3862924993643,3868286964772), powerIntervalFromScaled (11087349824125881/20000000000000000:ℚ) (4218767621764,4224080673784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3390537865877,3407479563539)⟩,⟨powerIntervalFromScaled (312904721406649379/500000000000000000:ℚ) (5037352572600,5042392330215), powerIntervalFromScaled (13142005284007881/20000000000000000:ℚ) (5410057068755,5414906023064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4746433400319,4762760969433), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4931887012611,4947978508758)⟩,⟨powerIntervalFromScaled (235879774145699379/500000000000000000:ℚ) (3331696763607,3337041241614), powerIntervalFromScaled (10127751273687881/20000000000000000:ℚ) (3695469480372,3700838185156)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4429299732565,4445952950766), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4595251604257,4611746997679)⟩,⟨powerIntervalFromScaled (518471097948391451/1000000000000000000:ℚ) (3825186241015,3830550670417), powerIntervalFromScaled (110106747736211719/200000000000000000:ℚ) (4176153984266,4181475277090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3390537865877,3407479563539), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543)⟩,⟨powerIntervalFromScaled (623397934861991451/1000000000000000000:ℚ) (5008980279539,5014032951938), powerIntervalFromScaled (130881985069971719/200000000000000000:ℚ) (5377682915289,5382549965888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4931887012611,4947978508758), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5121178713961,5136996156201)⟩,⟨powerIntervalFromScaled (465946182096191451/1000000000000000000:ℚ) (3271805643099,3277140738609), powerIntervalFromScaled (100055002135291719/200000000000000000:ℚ) (3630392901006,3635761263694)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4595251604257,4611746997679), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4764499223711,4780805241564)⟩,⟨powerIntervalFromScaled (514060179462382913/1000000000000000000:ℚ) (3777670996278,3783037747976), powerIntervalFromScaled (545779727504150771/1000000000000000000:ℚ) (4123501876402,4128832474965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3704195019464,3721186437614)⟩,⟨powerIntervalFromScaled (620022059857382913/1000000000000000000:ℚ) (4969347149085,4974417469615), powerIntervalFromScaled (650755249603050771/1000000000000000000:ℚ) (5333803065235,5338694189740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5121178713961,5136996156201), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5314319846054,5329824479743)⟩,⟨powerIntervalFromScaled (459158255644482913/1000000000000000000:ℚ) (3202311000156,3207633202362), powerIntervalFromScaled (493187016533750771/1000000000000000000:ℚ) (3555391189998,3560757046177)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4764499223711,4780805241564), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4937051943065,4953136399448)⟩,⟨powerIntervalFromScaled (254366170802912257/500000000000000000:ℚ) (3720529793988,3725898183184), powerIntervalFromScaled (540108775478779593/1000000000000000000:ℚ) (4060971605006,4066311980727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3704195019464,3721186437614), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812)⟩,⟨powerIntervalFromScaled (307842241534712257/500000000000000000:ℚ) (4918570042711,4923662299815), powerIntervalFromScaled (646139195903479593/1000000000000000000:ℚ) (5278543319879,5283464012599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5314319846054,5329824479743), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5511321589727,5526473895697)⟩,⟨powerIntervalFromScaled (225699295990462257/500000000000000000:ℚ) (3123448623455,3128753526965), powerIntervalFromScaled (485126713244479593/1000000000000000000:ℚ) (3470705605361,3476065855088)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4937051943065,4953136399448), powerIntervalFromScaled (150912922907/205579776000:ℚ) (5112918987010,5128749068140)⟩,⟨powerIntervalFromScaled (251245363582540517/500000000000000000:ℚ) (3653939978462,3659308659761), powerIntervalFromScaled (533524370475954017/1000000000000000000:ℚ) (3988749757152,3994099676754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4032863848025,4049776064569)⟩,⟨powerIntervalFromScaled (305194013761090517/500000000000000000:ℚ) (4856792263803,4861910178789), powerIntervalFromScaled (640564902057154017/1000000000000000000:ℚ) (5212055561727,5217010712104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5511321589727,5526473895697), powerIntervalFromScaled (2647017413/3426329600:ℚ) (5712194969912,5726954673397)⟩,⟨powerIntervalFromScaled (221335083319690517/500000000000000000:ℚ) (3035487996563,3040770175518), powerIntervalFromScaled (476097405809754017/1000000000000000000:ℚ) (3376610095767,3381960577944)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (150912922907/205579776000:ℚ) (5112918987010,5128749068140), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5292109456551,5307651727810)⟩,⟨powerIntervalFromScaled (495338639625476577/1000000000000000000:ℚ) (3578106219669,3583473076351), powerIntervalFromScaled (65753772920477113/125000000000000000:ℚ) (3907049693970,3912408109430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4032863848025,4049776064569), powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832)⟩,⟨powerIntervalFromScaled (604135684523276577/1000000000000000000:ℚ) (4784183881326,4789330486952), powerIntervalFromScaled (79254462157789613/125000000000000000:ℚ) (5134518073999,5139511845959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2647017413/3426329600:ℚ) (5712194969912,5726954673397), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5916950860353,5931276939661)⟩,⟨powerIntervalFromScaled (432976118440376577/1000000000000000000:ℚ) (2938733559554,2943986442988), powerIntervalFromScaled (58262823134202113/125000000000000000:ℚ) (3273412450522,3278747818498)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5292109456551,5307651727810), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5660496479474,5675360377858)⟩,⟨powerIntervalFromScaled (234364396155921109/500000000000000000:ℚ) (3300430067326,3305769844827), powerIntervalFromScaled (52658043980086269/100000000000000000:ℚ) (3913030254117,3918388131547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344)⟩,⟨powerIntervalFromScaled (289593935231621109/500000000000000000:ℚ) (4497939936266,4503183758322), powerIntervalFromScaled (63550547352626269/100000000000000000:ℚ) (5151940291164,5156925532833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5916950860353,5931276939661), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6338152937812,6351485757980)⟩,⟨powerIntervalFromScaled (200558127149821109/500000000000000000:ℚ) (2627841008530,2632967489155), powerIntervalFromScaled (46409629942066269/100000000000000000:ℚ) (3252819809801,3258151598581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5660496479474,5675360377858), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6042283479080,6056327984011)⟩,⟨powerIntervalFromScaled (89848147154047291/200000000000000000:ℚ) (3101628924984,3106928532392), powerIntervalFromScaled (505957746616830903/1000000000000000000:ℚ) (3690881535132,3696250270903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (112235323816807291/200000000000000000:ℚ) (4294790274195,4300087070175), powerIntervalFromScaled (616584135932330903/1000000000000000000:ℚ) (4929088106129,4934175881739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6338152937812,6351485757980), powerIntervalFromScaled (536919011/642436800:ℚ) (6775011954168,6787178672172)⟩,⟨powerIntervalFromScaled (75231133390827291/200000000000000000:ℚ) (2392095638202,2397090769533), powerIntervalFromScaled (438192100783030903/1000000000000000000:ℚ) (2990670039984,2995939217025)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6042283479080,6056327984011), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (261730826046112769/500000000000000000:ℚ) (3879171484798,3884532231792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (317801864401062769/500000000000000000:ℚ) (5153105640891,5158090308913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6775011954168,6787178672172), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225094402291712769/500000000000000000:ℚ) (3111209596000,3116511556319)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14003017742942,14024861822248)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343495227781/1250000000000:ℚ) (1511100759171,1515270881298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4678663153723/10000000000000:ℚ) (3291549419543,3296887783360)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14003017742942,14024861822248), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16548846328779,16587484753569)⟩,⟨powerIntervalFromScaled (137062477912982913/1000000000000000000:ℚ) (546190129005,548510828051), powerIntervalFromScaled (475375869921130903/1000000000000000000:ℚ) (3369126265257,3374475807782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497)⟩,⟨powerIntervalFromScaled (28292401877482913/1000000000000000000:ℚ) (54306309427,54720947121), powerIntervalFromScaled (375054209313930903/1000000000000000000:ℚ) (2381855226151,2386843906600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723), powerIntervalFromScaled (574496653/428291200:ℚ) (18858382478403,18913849248476)⟩,⟨powerIntervalFromScaled (328885324149482913/1000000000000000000:ℚ) (1965413716023,1970082229267), powerIntervalFromScaled (708012319411830903/1000000000000000000:ℚ) (6034138380847,6038585210767)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16548846328779,16587484753569), powerIntervalFromScaled (263954041/201548800:ℚ) (17907703399578,17956073467485)⟩,⟨powerIntervalFromScaled (338089928417909201/1000000000000000000:ℚ) (2046405059250,2051145159033), powerIntervalFromScaled (106738211737211719/200000000000000000:ℚ) (3990573032035,3995922734014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16970050813208,17011652025323)⟩,⟨powerIntervalFromScaled (238449015621609201/1000000000000000000:ℚ) (1227870952627,1231632196423), powerIntervalFromScaled (87849782893971719/200000000000000000:ℚ) (3001227951090,3006500278709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18858382478403,18913849248476), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20427448324337,20495112049947)⟩,⟨powerIntervalFromScaled (569043543380309201/1000000000000000000:ℚ) (4383156074521,4388431511633), powerIntervalFromScaled (157518983386451719/200000000000000000:ℚ) (7051718870342,7055312012567)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (17907703399578,17956073467485), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247)⟩,⟨powerIntervalFromScaled (410752634398988151/1000000000000000000:ℚ) (2720710764231,2725880353578), powerIntervalFromScaled (77886958465371823/125000000000000000:ℚ) (5005427571834,5010481844913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16970050813208,17011652025323), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (316987375761988151/1000000000000000000:ℚ) (1862270985338,1866841251204), powerIntervalFromScaled (66929011388671823/125000000000000000:ℚ) (4009632605160,4014979959612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20427448324337,20495112049947), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420)⟩,⟨powerIntervalFromScaled (662727126874888151/1000000000000000000:ℚ) (5477966259130,5482776338655), powerIntervalFromScaled (112408184767534323/125000000000000000:ℚ) (8561300425458,8563239997115)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20054368220286,20119079209677)⟩,⟨powerIntervalFromScaled (517109970073047921/1000000000000000000:ℚ) (3810503870926,3815869110313), powerIntervalFromScaled (126726634037335673/200000000000000000:ℚ) (5129749916736,5134746008281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19221500660169,19279737694553)⟩,⟨powerIntervalFromScaled (430106894862947921/1000000000000000000:ℚ) (2910287213255,2915530606405), powerIntervalFromScaled (109939803734855673/200000000000000000:ℚ) (4166893915213,4172216915157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420), powerIntervalFromScaled (443741869/302323200:ℚ) (22907795320330,22995872041637)⟩,⟨powerIntervalFromScaled (791084015533747921/1000000000000000000:ℚ) (7097468063473,7101017550044), powerIntervalFromScaled (184262490676535673/200000000000000000:ℚ) (8870103221810,8871654301656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20054368220286,20119079209677), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20798987008942,20869622873416)⟩,⟨powerIntervalFromScaled (276159609594078563/500000000000000000:ℚ) (4195983254825,4201300791459), powerIntervalFromScaled (26938201510231971/40000000000000000:ℚ) (5608178776013,5612910895938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19221500660169,19279737694553), powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242)⟩,⟨powerIntervalFromScaled (234516231588228563/500000000000000000:ℚ) (3303558670479,3308898937706), powerIntervalFromScaled (23739144801535971/40000000000000000:ℚ) (4661224513972,4666416029265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22907795320330,22995872041637), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23768569823375,23864031053147)⟩,⟨powerIntervalFromScaled (418830964596278563/500000000000000000:ℚ) (7717070557863,7719987577654), powerIntervalFromScaled (38915834229155971/40000000000000000:ℚ) (9605976437892,9606539595071)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564)⟩ ![
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20798987008942,20869622873416), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21176768221006,21250457918746)⟩,⟨powerIntervalFromScaled (151735099628494071/250000000000000000:ℚ) (4816712181396,4821846130899), powerIntervalFromScaled (673795206553659183/1000000000000000000:ℚ) (5612323463805,5617053029355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20403865975756,20471342111740)⟩,⟨powerIntervalFromScaled (131898720336044071/250000000000000000:ℚ) (3924063477235,3929420327121), powerIntervalFromScaled (595883625853059183/1000000000000000000:ℚ) (4688884458909,4694066279506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23768569823375,23864031053147), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24205357054156,24304621456462)⟩,⟨powerIntervalFromScaled (225974669989319071/250000000000000000:ℚ) (8625908014884,8627767629317), powerIntervalFromScaled (979211560325259183/1000000000000000000:ℚ) (9697341819381,9697776454282)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21176768221006,21250457918746), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21558203815588,21635008799348)⟩,⟨powerIntervalFromScaled (156061475282545279/250000000000000000:ℚ) (5018951138234,5023999298626), powerIntervalFromScaled (13848587068778787/20000000000000000:ℚ) (5840838860476,5845420778851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20403865975756,20471342111740), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20806420709303,20877116357875)⟩,⟨powerIntervalFromScaled (136738919151295279/250000000000000000:ℚ) (4136506180643,4141834571500), powerIntervalFromScaled (12332802185832787/20000000000000000:ℚ) (4929742739385,4934830234990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24205357054156,24304621456462), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24646418633815,24749560777318)⟩,⟨powerIntervalFromScaled (231776196111295279/250000000000000000:ℚ) (8951806468612,8953252118804), powerIntervalFromScaled (20077691024718787/20000000000000000:ℚ) (10056797426275,10056880611601)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21558203815588,21635008799348), powerIntervalFromScaled (295794799127/205579776000:ℚ) (21943298628296,22023280739669)⟩,⟨powerIntervalFromScaled (320641110284749331/500000000000000000:ℚ) (5220596465091,5225547257970), powerIntervalFromScaled (177699697069182789/250000000000000000:ℚ) (6068912582778,6073334144317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20806420709303,20877116357875), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21213202150433,21287188037604)⟩,⟨powerIntervalFromScaled (283051954970499331/500000000000000000:ℚ) (4350069803925,4355353545338), powerIntervalFromScaled (159297379517557789/250000000000000000:ℚ) (5171925312872,5176900663709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24646418633815,24749560777318), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25091760283611,25198855200859)⟩,⟨powerIntervalFromScaled (475051851196099331/500000000000000000:ℚ) (9278543573605,9279556844225), powerIntervalFromScaled (257089058598932789/250000000000000000:ℚ) (10416929083534,10417550527243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (21943298628296,22023280739669), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22332057461417,22415278928583)⟩,⟨powerIntervalFromScaled (65804719711804209/100000000000000000:ℚ) (5421466593686,5426309102996), powerIntervalFromScaled (728901136035083147/1000000000000000000:ℚ) (6296356180711,6300605386436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21213202150433,21287188037604), powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719)⟩,⟨powerIntervalFromScaled (58503754933174209/100000000000000000:ℚ) (4564554913621,4569778422331), powerIntervalFromScaled (657529613648683147/1000000000000000000:ℚ) (5415229326036,5420075362987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25091760283611,25198855200859), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25541387684931,25652510869637)⟩,⟨powerIntervalFromScaled (97289336264954209/100000000000000000:ℚ) (9605940426132,9606503633720), powerIntervalFromScaled (1052624330140483147/1000000000000000000:ℚ) (10777986752548,10779166122897)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (81/128:ℚ) (3704817819178,3721809210705)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22332057461417,22415278928583), powerIntervalFromScaled (119766738413/82231910400:ℚ) (22527812377360,22612676978190)⟩,⟨powerIntervalFromScaled (137162208651941571/200000000000000000:ℚ) (5759346556153,5763982649683), powerIntervalFromScaled (14538018531037139/20000000000000000:ℚ) (6271095015519,6275363963119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719), powerIntervalFromScaled (147547482737/102789888000:ℚ) (21831312646879,21910367568361)⟩,⟨powerIntervalFromScaled (123005386736261571/200000000000000000:ℚ) (4910886969692,4915982479651), powerIntervalFromScaled (13133399711379139/20000000000000000:ℚ) (5404875187309,5409727057177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25541387684931,25652510869637), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25767810307093,25880976079049)⟩,⟨powerIntervalFromScaled (201348813122221571/200000000000000000:ℚ) (10098672206709,10098817022308), powerIntervalFromScaled (21074616732755139/20000000000000000:ℚ) (10794541512807,10795746893292)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3704817819178,3721809210705), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (119766738413/82231910400:ℚ) (22527812377360,22612676978190), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22724485084420,22811008519924)⟩,⟨powerIntervalFromScaled (138822843133447669/200000000000000000:ℚ) (5861642624732,5866210446579), powerIntervalFromScaled (367811125670758059/500000000000000000:ℚ) (6381473868029,6385655469606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147547482737/102789888000:ℚ) (21831312646879,21910367568361), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22039469376086,22120249864648)⟩,⟨powerIntervalFromScaled (124892848523827669/200000000000000000:ℚ) (5021519534479,5026566527943), powerIntervalFromScaled (333273192906958059/500000000000000000:ℚ) (5524212391098,5528995293669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25767810307093,25880976079049), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25995306479895,26110533884252)⟩,⟨powerIntervalFromScaled (203622801728107669/200000000000000000:ℚ) (10265715641835,10266108824713), powerIntervalFromScaled (532787393887158059/500000000000000000:ℚ) (10972243261032,10973730166291)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (83/128:ℚ) (3906194159400,3923152091936)⟩ ![
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22724485084420,22811008519924), powerIntervalFromScaled (201221029313/137053184000:ℚ) (22922076173733,23010274192625)⟩,⟨powerIntervalFromScaled (21948392818327163/31250000000000000:ℚ) (5963651921441,5968149072055), powerIntervalFromScaled (372137659255179763/500000000000000000:ℚ) (6491589253824,6495680945659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22039469376086,22120249864648), powerIntervalFromScaled (49615595537/34263296000:ℚ) (22248687298943,22331211399331)⟩,⟨powerIntervalFromScaled (19807718729783413/31250000000000000:ℚ) (5132282667678,5137277527910), powerIntervalFromScaled (338184519590479763/500000000000000000:ℚ) (5643714958672,5648425033003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25995306479895,26110533884252), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26223876902564,26341185041369)⟩,⟨powerIntervalFromScaled (16084854839593269/15625000000000000:ℚ) (10432832726815,10433478364914), powerIntervalFromScaled (538683201692379763/500000000000000000:ℚ) (11150066322899,11151839159464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3906194159400,3923152091936), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (22922076173733,23010274192625), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23120586234442,23210474633006)⟩,⟨powerIntervalFromScaled (355256927078934777/500000000000000000:ℚ) (6065353798309,6069777959175), powerIntervalFromScaled (3764299270696107/5000000000000000:ℚ) (6601419805886,6605419109241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49615595537/34263296000:ℚ) (22248687298943,22331211399331), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231)⟩,⟨powerIntervalFromScaled (321587483339434777/500000000000000000:ℚ) (5243154074856,5248093261186), powerIntervalFromScaled (3430688441808607/5000000000000000:ℚ) (5763360082286,5767993546820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26223876902564,26341185041369), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26453522271945,26572930303978)⟩,⟨powerIntervalFromScaled (520346963520484777/500000000000000000:ℚ) (10600002773238,10600904864085), powerIntervalFromScaled (5445527106182107/5000000000000000:ℚ) (11327989354063,11330052434817)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (85/128:ℚ) (4113328878855,4130202498758)⟩ ![
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23120586234442,23210474633006), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23320015853717,23411610475669)⟩,⟨powerIntervalFromScaled (359304908930879549/500000000000000000:ℚ) (6166727930089,6171076863196), powerIntervalFromScaled (380687793749023427/500000000000000000:ℚ) (6710944475467,6714848996088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22670309694684,22756375392270)⟩,⟨powerIntervalFromScaled (326223955128779549/500000000000000000:ℚ) (5354111844322,5358991891917), powerIntervalFromScaled (347926039579073427/500000000000000000:ℚ) (5883125326748,5887678479098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26453522271945,26572930303978), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26684243282518,26805770423133)⟩,⟨powerIntervalFromScaled (525951710806029549/500000000000000000:ℚ) (10767205346914,10768367797970), powerIntervalFromScaled (550395791122223427/500000000000000000:ℚ) (11505991262124,11508348806621)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4113328878855,4130202498758), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23320015853717,23411610475669), powerIntervalFromScaled (814542909/548212736:ℚ) (23520365616764,23613682353122)⟩,⟨powerIntervalFromScaled (726636214452985147/1000000000000000000:ℚ) (6267754306361,6272025853673), powerIntervalFromScaled (153964450194520101/200000000000000000:ℚ) (6820142524475,6823949952073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22670309694684,22756375392270), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22882715645328,22970579447486)⟩,⟨powerIntervalFromScaled (661665598549685147/1000000000000000000:ℚ) (5465134434329,5469951953948), powerIntervalFromScaled (141102392081800101/200000000000000000:ℚ) (6002988617306,6007457834022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26684243282518,26805770423133), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26916040626420,27039706147380)⟩,⟨powerIntervalFromScaled (1063058957333085147/1000000000000000000:ℚ) (10934420261985,10935846891003), powerIntervalFromScaled (222484926079680101/200000000000000000:ℚ) (11684051200875,11686707335660)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358)⟩ ![
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23520365616764,23613682353122), powerIntervalFromScaled (613321879687/411159552000:ℚ) (23721636106842,23816690895793)⟩,⟨powerIntervalFromScaled (367296399947193349/500000000000000000:ℚ) (6368413223985,6372605306892), powerIntervalFromScaled (778199579994370927/1000000000000000000:ℚ) (6928993518217,6932701625949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22882715645328,22970579447486), powerIntervalFromScaled (151445394359/102789888000:ℚ) (23096185745190,23185865935062)⟩,⟨powerIntervalFromScaled (335413901375393349/500000000000000000:ℚ) (5576200660989,5580952338716), powerIntervalFromScaled (715117083921270927/1000000000000000000:ℚ) (6122928228223,6127309964544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26916040626420,27039706147380), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27148914993455,27274738222774)⟩,⟨powerIntervalFromScaled (537080150429993349/500000000000000000:ℚ) (11101627575260,11103322110637), powerIntervalFromScaled (1124004312692470927/1000000000000000000:ℚ) (11862148564799,11865107323739)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (23721636106842,23816690895793), powerIntervalFromScaled (76967072203/51394944000:ℚ) (23923827905277,24020636732046)⟩,⟨powerIntervalFromScaled (742479332895682113/1000000000000000000:ℚ) (6468685279949,6472795898715), powerIntervalFromScaled (157301462594360559/200000000000000000:ℚ) (7037477318487,7041083962426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (23096185745190,23185865935062), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345)⟩,⟨powerIntervalFromScaled (679934296730482113/1000000000000000000:ℚ) (5687289686859,5691972283827), powerIntervalFromScaled (144933440880340559/200000000000000000:ℚ) (6242922771945,6247213561538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27148914993455,27274738222774), powerIntervalFromScaled (819326371/513949440:ℚ) (27382867071120,27510867392904)⟩,⟨powerIntervalFromScaled (1085207221556982113/1000000000000000000:ℚ) (11268807580788,11270773661937), powerIntervalFromScaled (227106075811520559/200000000000000000:ℚ) (12040262983782,12043528308400)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406)⟩ ![
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (23923827905277,24020636732046), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24126941591476,24225520488192)⟩,⟨powerIntervalFromScaled (375147787426028393/500000000000000000:ℚ) (6568551364532,6572578597731), powerIntervalFromScaled (794745191224637637/1000000000000000000:ℚ) (7145574076976,7149077195566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23526321318735,23619689369871)⟩,⟨powerIntervalFromScaled (344492428485628393/500000000000000000:ℚ) (5798381010124,5802991362229), powerIntervalFromScaled (734162079392537637/1000000000000000000:ℚ) (6362951188863,6367147643553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27382867071120,27510867392904), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27617897544614,27748094398902)⟩,⟨powerIntervalFromScaled (548099745718178393/500000000000000000:ℚ) (11435940804658,11438181982375), powerIntervalFromScaled (1147002582295637637/1000000000000000000:ℚ) (12218374318034,12221950057852)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406), powerIntervalFromScaled (179/256:ℚ) (4600556328440,4617046216446)⟩ ![
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24126941591476,24225520488192), powerIntervalFromScaled (1238717249059/822319104000:ℚ) (24228844323030,24328314281391)⟩,⟨powerIntervalFromScaled (382172237182600513/500000000000000000:ℚ) (6749262511067,6753133254050), powerIntervalFromScaled (198152527052120569/250000000000000000:ℚ) (7117507656751,7121037885286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23526321318735,23619689369871), powerIntervalFromScaled (306139048403/205579776000:ℚ) (23634521446264,23728822981879)⟩,⟨powerIntervalFromScaled (352141223545550513/500000000000000000:ℚ) (5987689921132,5992170046580), powerIntervalFromScaled (183165244564320569/250000000000000000:ℚ) (6343927083030,6348138711129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27617897544614,27748094398902), powerIntervalFromScaled (329679504211/205579776000:ℚ) (27735817393298,27867119821290)⟩,⟨powerIntervalFromScaled (556720034839500513/500000000000000000:ℚ) (11699634796205,11702317253056), powerIntervalFromScaled (286622665549595569/250000000000000000:ℚ) (12210408945889,12213970721979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4600556328440,4617046216446), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (1238717249059/822319104000:ℚ) (24228844323030,24328314281391), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24330977742939,24431342788509)⟩,⟨powerIntervalFromScaled (19205789073538347/25000000000000000:ℚ) (6799535585701,6803361532131), powerIntervalFromScaled (19916103556226241/25000000000000000:ℚ) (7170565808742,7174044652093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306139048403/205579776000:ℚ) (23634521446264,23728822981879), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384)⟩,⟨powerIntervalFromScaled (17719981881623347/25000000000000000:ℚ) (6043952918743,6048392646519), powerIntervalFromScaled (18433316313413741/25000000000000000:ℚ) (6403192428990,6407356514949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (329679504211/205579776000:ℚ) (27735817393298,27867119821290), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27854007096858,27986419979469)⟩,⟨powerIntervalFromScaled (27973221749208347/25000000000000000:ℚ) (11783982836007,11786808290083), powerIntervalFromScaled (28803796533626241/25000000000000000:ℚ) (12298587109582,12302303889387)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (181/256:ℚ) (4712830091770,4729196904484)⟩ ![
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24330977742939,24431342788509), powerIntervalFromScaled (414515548311/274106368000:ℚ) (24433341923096,24534606087266)⟩,⟨powerIntervalFromScaled (193025242143035951/250000000000000000:ℚ) (6849697060601,6853477770145), powerIntervalFromScaled (200165136553208163/250000000000000000:ℚ) (7223515797097,7226942789777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384), powerIntervalFromScaled (102479450759/68526592000:ℚ) (23851721817240,23947904196173)⟩,⟨powerIntervalFromScaled (178325504793160951/250000000000000000:ℚ) (6100205937287,6104604511505), powerIntervalFromScaled (185497589275883163/250000000000000000:ℚ) (6462453872873,6466569620595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27854007096858,27986419979469), powerIntervalFromScaled (66195761617/41115955200:ℚ) (27972466740306,28105994965398)⟩,⟨powerIntervalFromScaled (281100975991010951/250000000000000000:ℚ) (11868309497631,11871278795609), powerIntervalFromScaled (289449858506508163/250000000000000000:ℚ) (12386752199327,12390624884619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4712830091770,4729196904484), powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932)⟩ ![
    ⟨⟨powerIntervalFromScaled (414515548311/274106368000:ℚ) (24433341923096,24534606087266), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24535936935275,24638104255255)⟩,⟨powerIntervalFromScaled (193988165576699573/250000000000000000:ℚ) (6899744644747,6903479686713), powerIntervalFromScaled (80465928890668887/100000000000000000:ℚ) (7276355252764,7279729939304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102479450759/68526592000:ℚ) (23851721817240,23947904196173), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23960722241457,24057851993860)⟩,⟨powerIntervalFromScaled (179447662930299573/250000000000000000:ℚ) (6156446528356,6160803202421), powerIntervalFromScaled (74663406276718887/100000000000000000:ℚ) (6521708902851,6525775525835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (27972466740306,28105994965398), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28091196408513,28225844870886)⟩,⟨powerIntervalFromScaled (282466286006949573/250000000000000000:ℚ) (11952612423930,11955726401498), powerIntervalFromScaled (116343335046978887/100000000000000000:ℚ) (12474901786965,12478931268203)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932), powerIntervalFromScaled (183/256:ℚ) (4826564785736,4842794368817)⟩ ![
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24535936935275,24638104255255), powerIntervalFromScaled (1248376040807/822319104000:ℚ) (24638762851134,24741837369945)⟩,⟨powerIntervalFromScaled (779786615350375727/1000000000000000000:ℚ) (6949676063954,6953365017255), powerIntervalFromScaled (808640339304716869/1000000000000000000:ℚ) (7329081823481,7332403758393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23960722241457,24057851993860), powerIntervalFromScaled (308737656151/205579776000:ℚ) (24069989611737,24168071381887)⟩,⟨powerIntervalFromScaled (722265145968575727/1000000000000000000:ℚ) (6212672262182,6216986298768), powerIntervalFromScaled (751263740498916869/1000000000000000000:ℚ) (6580955025565,6584971746886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28091196408513,28225844870886), powerIntervalFromScaled (110759370653/68526592000:ℚ) (28210196186211,28345969787595)⟩,⟨powerIntervalFromScaled (1135312562674175727/1000000000000000000:ℚ) (12036889271123,12040148753003), powerIntervalFromScaled (1169053581069716869/1000000000000000000:ℚ) (12563033457682,12567220614031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4826564785736,4842794368817), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1248376040807/822319104000:ℚ) (24638762851134,24741837369945), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24741819742215,24845805508680)⟩,⟨powerIntervalFromScaled (391801399530962461/500000000000000000:ℚ) (6999489060707,7003131513827), powerIntervalFromScaled (101575458318167127/125000000000000000:ℚ) (7381693173593,7384961921337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (308737656151/205579776000:ℚ) (24069989611737,24168071381887), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527)⟩,⟨powerIntervalFromScaled (363362737561112461/500000000000000000:ℚ) (6268880727376,6273151398407), powerIntervalFromScaled (94484920178754627/125000000000000000:ℚ) (6640189765862,6644155818152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (28210196186211,28345969787595), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28329466157993,28466369807036)⟩,⟨powerIntervalFromScaled (570373066284812461/500000000000000000:ℚ) (12121137708666,12124543508637), powerIntervalFromScaled (146832512047617127/125000000000000000:ℚ) (12651144809847,12655490509207)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (185/256:ℚ) (4941763142172,4957841155536)⟩ ![
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24741819742215,24845805508680), powerIntervalFromScaled (1253205436681/822319104000:ℚ) (24845107679942,24950008748680)⟩,⟨powerIntervalFromScaled (49212574059553801/62500000000000000:ℚ) (7049181393997,7052776944949), powerIntervalFromScaled (6532393919446621/8000000000000000:ℚ) (7434186983906,7437402118851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527), powerIntervalFromScaled (12401478401/8223191040:ℚ) (24289325550265,24389325317882)⟩,⟨powerIntervalFromScaled (45698225783616301/62500000000000000:ℚ) (6325069530677,6329296117303), powerIntervalFromScaled (6083847174808221/8000000000000000:ℚ) (6699410666555,6703325291980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28329466157993,28466369807036), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28449006408313,28587045020572)⟩,⟨powerIntervalFromScaled (71635364158166301/62500000000000000:ℚ) (12205355419115,12208908340040), powerIntervalFromScaled (9442022936960221/8000000000000000:ℚ) (12739233454911,12743738553935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4941763142172,4957841155536), powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067)⟩ ![
    ⟨⟨powerIntervalFromScaled (1253205436681/822319104000:ℚ) (24845107679942,24950008748680), powerIntervalFromScaled (627810067309/411159552000:ℚ) (24948626735625,25054447167041)⟩,⟨powerIntervalFromScaled (791181744685298477/1000000000000000000:ℚ) (7098750839150,7102299095442), powerIntervalFromScaled (205119257231126433/250000000000000000:ℚ) (7486560951507,7489722057894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12401478401/8223191040:ℚ) (24289325550265,24389325317882), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24399394298005,24500360059886)⟩,⟨powerIntervalFromScaled (735603531717598477/1000000000000000000:ℚ) (6381236296698,6385418089277), powerIntervalFromScaled (191267079552251433/250000000000000000:ℚ) (6758615288169,6762477738413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28449006408313,28587045020572), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28568817021486,28707995519418)⟩,⟨powerIntervalFromScaled (1151571617522398477/1000000000000000000:ℚ) (12289540098000,12293240931850), powerIntervalFromScaled (296457966040551433/250000000000000000:ℚ) (12827297017256,12831962361374)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067), powerIntervalFromScaled (187/256:ℚ) (5058427868245,5074339787460)⟩ ![
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (24948626735625,25054447167041), powerIntervalFromScaled (83868988837/54821273600:ℚ) (25052376980457,25159120840738)⟩,⟨powerIntervalFromScaled (39747222503521163/50000000000000000:ℚ) (7148195187669,7151695766264), powerIntervalFromScaled (824387003149673867/1000000000000000000:ℚ) (7538812789617,7541919461527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24399394298005,24500360059886), powerIntervalFromScaled (103778754633/68526592000:ℚ) (24509730350794,24611666780305)⟩,⟨powerIntervalFromScaled (37001060315421163/50000000000000000:ℚ) (6437378667687,6441514965758), powerIntervalFromScaled (769641597106373867/1000000000000000000:ℚ) (6817801208710,6821610744951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28568817021486,28707995519418), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28688898081689,28829221394642)⟩,⟨powerIntervalFromScaled (57848173932826163/50000000000000000:ℚ) (12373689453691,12377538981567), powerIntervalFromScaled (1191397058540073867/1000000000000000000:ℚ) (12915333134079,12920159557521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5058427868245,5074339787460), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (83868988837/54821273600:ℚ) (25052376980457,25159120840738), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25156358485518,25264029846619)⟩,⟨powerIntervalFromScaled (798689273067063117/1000000000000000000:ℚ) (7197512247077,7200964774357), powerIntervalFromScaled (165655826477555919/200000000000000000:ℚ) (7590940227436,7593992068749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103778754633/68526592000:ℚ) (24509730350794,24611666780305), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735)⟩,⟨powerIntervalFromScaled (744424610100763117/1000000000000000000:ℚ) (6493494303284,6497584415551), powerIntervalFromScaled (154840141059875919/200000000000000000:ℚ) (6876966023434,6880721916323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28688898081689,28829221394642), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28809249672962,28950722737166)⟩,⟨powerIntervalFromScaled (1162341383190263117/1000000000000000000:ℚ) (12457801207278,12461800199438), powerIntervalFromScaled (239389684288495919/200000000000000000:ℚ) (13003339455271,13008327781092)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (189/256:ℚ) (5176561646935,5192292764602)⟩ ![
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25156358485518,25264029846619), powerIntervalFromScaled (1262864228429/822319104000:ℚ) (25260571321772,25369174261415)⟩,⟨powerIntervalFromScaled (401208092890198531/500000000000000000:ℚ) (7246699840768,7250103952494), powerIntervalFromScaled (832153386576821829/1000000000000000000:ℚ) (7642941009990,7645937634348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735), powerIntervalFromScaled (312635567773/205579776000:ℚ) (24731204728769,24835096542606)⟩,⟨powerIntervalFromScaled (374406858513498531/500000000000000000:ℚ) (6549580880298,6553624124602), powerIntervalFromScaled (778745614695921829/1000000000000000000:ℚ) (6936107344616,6939808874257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28809249672962,28950722737166), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28929871879210,29072499637764)⟩,⟨powerIntervalFromScaled (583852652262398531/500000000000000000:ℚ) (12541873092447,12546022308331), powerIntervalFromScaled (1202485924211721829/1000000000000000000:ℚ) (13091313643286,13096464683387)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5176561646935,5192292764602), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262864228429/822319104000:ℚ) (25260571321772,25369174261415), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25365015560069,25474554161730)⟩,⟨powerIntervalFromScaled (403062580229869049/500000000000000000:ℚ) (7295755807845,7299111149123), powerIntervalFromScaled (167201947161957397/200000000000000000:ℚ) (7694812897985,7697753928759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312635567773/205579776000:ℚ) (24731204728769,24835096542606), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24842343232191,24947219777183)⟩,⟨powerIntervalFromScaled (376594250579719049/500000000000000000:ℚ) (6605636092469,6609631795768), powerIntervalFromScaled (156655259471017397/200000000000000000:ℚ) (6995222801341,6998869257268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28929871879210,29072499637764), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29050764784199,29194552187065)⟩,⟨powerIntervalFromScaled (586527608101769049/500000000000000000:ℚ) (12625902855357,12630203043611), powerIntervalFromScaled (241601907668657397/200000000000000000:ℚ) (13179253373036,13184567928188)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (191/256:ℚ) (5296167137510,5311702564614)⟩ ![
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25365015560069,25474554161730), powerIntervalFromScaled (1267693624303/822319104000:ℚ) (25469691271147,25580169624050)⟩,⟨powerIntervalFromScaled (404908084748971917/500000000000000000:ℚ) (7344678002989,7347984228225), powerIntervalFromScaled (839848150332729757/1000000000000000000:ℚ) (7746553667660,7749438737906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24842343232191,24947219777183), powerIntervalFromScaled (313934871647/205579776000:ℚ) (24953749397133,25059615375564)⟩,⟨powerIntervalFromScaled (378774468355071917/500000000000000000:ℚ) (6661657650266,6665605148612), powerIntervalFromScaled (787792725484129757/1000000000000000000:ℚ) (7054310039272,7057900720429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29050764784199,29194552187065), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29171928471560,29316880475554)⟩,⟨powerIntervalFromScaled (589195545955471917/500000000000000000:ℚ) (12709888254527,12714340153028), powerIntervalFromScaled (1213519235483129757/1000000000000000000:ℚ) (13267156331758,13272635191628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5296167137510,5311702564614), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (1267693624303/822319104000:ℚ) (25469691271147,25580169624050), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25574598525629,25686020724738)⟩,⟨powerIntervalFromScaled (162697837085872221/200000000000000000:ℚ) (7393464296303,7396721069169), powerIntervalFromScaled (84366860054393481/100000000000000000:ℚ) (7798161110654,7800989863081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313934871647/205579776000:ℚ) (24953749397133,25059615375564), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680)⟩,⟨powerIntervalFromScaled (152378999605592221/200000000000000000:ℚ) (6717643280652,6721541919167), powerIntervalFromScaled (79229487143813481/100000000000000000:ℚ) (7113366720455,7116900935173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29171928471560,29316880475554), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29293363024790,29439484593568)⟩,⟨powerIntervalFromScaled (236742581094132221/200000000000000000:ℚ) (12793827060709,12798431396591), powerIntervalFromScaled (121901498742693481/100000000000000000:ℚ) (13355020218913,13360664162085)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (193/256:ℚ) (5417246975982,5432571643221)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25574598525629,25686020724738), powerIntervalFromScaled (424174340059/274106368000:ℚ) (25679737394025,25792107540038)⟩,⟨powerIntervalFromScaled (817144180928511051/1000000000000000000:ℚ) (7442112573173,7445319566569), powerIntervalFromScaled (169494211398299511/200000000000000000:ℚ) (7849633033852,7852405120782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680), powerIntervalFromScaled (105078058507/68526592000:ℚ) (25177365066344,25285224047300)⟩,⟨powerIntervalFromScaled (766226659598211051/1000000000000000000:ℚ) (6773590726889,6777439859742), powerIntervalFromScaled (159356541543539511/200000000000000000:ℚ) (7172390523104,7175867589078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29293363024790,29439484593568), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29415068527248,29562364631305)⟩,⟨powerIntervalFromScaled (1189020630844611051/1000000000000000000:ℚ) (12877717056786,12882474546466), powerIntervalFromScaled (244899353223639511/200000000000000000:ℚ) (13442842746069,13448652540068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5417246975982,5432571643221), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (424174340059/274106368000:ℚ) (25679737394025,25792107540038), powerIntervalFromScaled (637468859057/411159552000:ℚ) (25785107946734,25898430146073)⟩,⟨powerIntervalFromScaled (820781128808935889/1000000000000000000:ℚ) (7490620734139,7493777630149), powerIntervalFromScaled (425627745186392921/500000000000000000:ℚ) (7900967259271,7903682342601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105078058507/68526592000:ℚ) (25177365066344,25285224047300), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25289574747610,25398437312027)⟩,⟨powerIntervalFromScaled (770543896040835889/1000000000000000000:ℚ) (6829497748326,6833296738710), powerIntervalFromScaled (400628103484092921/500000000000000000:ℚ) (7231379141411,7234798385678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29415068527248,29562364631305), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29537045062162,29685520678813)⟩,⟨powerIntervalFromScaled (1194314242131235889/1000000000000000000:ℚ) (12961556037654,12966467386854), powerIntervalFromScaled (614982271823392921/500000000000000000:ℚ) (13530621636786,13536598038103)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (195/256:ℚ) (5539803775552,5554902434640)⟩ ![
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (25785107946734,25898430146073), powerIntervalFromScaled (1277352416051/822319104000:ℚ) (25890710254041,26004988618844)⟩,⟨powerIntervalFromScaled (10305000025268523/12500000000000000:ℚ) (7538986694749,7542093184608), powerIntervalFromScaled (26719433485363547/31250000000000000:ℚ) (7952161623902,7954819375068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25289574747610,25398437312027), powerIntervalFromScaled (3723923287/2418585600:ℚ) (25402052444393,25511923323302)⟩,⟨powerIntervalFromScaled (9685583526363523/12500000000000000:ℚ) (6885362120200,6889110340306), powerIntervalFromScaled (25178604436794797/31250000000000000:ℚ) (7290330285337,7293691044253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29537045062162,29685520678813), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29659292712624,29808952826002)⟩,⟨powerIntervalFromScaled (14994921419553523/12500000000000000:ℚ) (13045341810113,13050407713888), powerIntervalFromScaled (38606821632732297/31250000000000000:ℚ) (13618354626512,13624498380629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5539803775552,5554902434640), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (1277352416051/822319104000:ℚ) (25890710254041,26004988618844), powerIntervalFromScaled (106647259499/68526592000:ℚ) (25996544386120,26111783034237)⟩,⟨powerIntervalFromScaled (828000773653096977/1000000000000000000:ℚ) (7587208385435,7590264169484), powerIntervalFromScaled (26836567858077391/31250000000000000:ℚ) (8003213979608,8005814079542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3723923287/2418585600:ℚ) (25402052444393,25511923323302), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404)⟩,⟨powerIntervalFromScaled (779134992688296977/1000000000000000000:ℚ) (6941181633444,6944878464439), powerIntervalFromScaled (12658751338674633/15625000000000000:ℚ) (7349241680436,7352543299654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29659292712624,29808952826002), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29781811561592,29932661162636)⟩,⟨powerIntervalFromScaled (1204859019511396977/1000000000000000000:ℚ) (13129072192757,13134293335522), powerIntervalFromScaled (19388406004662133/15625000000000000:ℚ) (13706039462477,13712351303889)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (197/256:ℚ) (5663840127038,5678697351991)⟩ ![
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (25996544386120,26111783034237), powerIntervalFromScaled (3016898381/1934868480:ℚ) (26102610413035,26218813468016)⟩,⟨powerIntervalFromScaled (831583416925326921/1000000000000000000:ℚ) (7635283751377,7638288539028), powerIntervalFromScaled (431250180643867951/500000000000000000:ℚ) (8054122192977,8056664332072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404), powerIntervalFromScaled (317832783269/205579776000:ℚ) (25627812236825,25739713966446)⟩,⟨powerIntervalFromScaled (783408802794326921/1000000000000000000:ℚ) (6996954094489,7000598926492), powerIntervalFromScaled (407295205565367951/500000000000000000:ℚ) (7408111067652,7411352902098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29781811561592,29932661162636), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29904601691894,30056645778339)⟩,⟨powerIntervalFromScaled (1210110134472526921/1000000000000000000:ℚ) (13212745015869,13218122071420), powerIntervalFromScaled (623141796160017951/500000000000000000:ℚ) (13793673903589,13800154555828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5663840127038,5678697351991), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (3016898381/1934868480:ℚ) (26102610413035,26218813468016), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26208908404736,26326079995828)⟩,⟨powerIntervalFromScaled (835147905193512689/1000000000000000000:ℚ) (7683210752386,7686164262083), powerIntervalFromScaled (433106206148425889/500000000000000000:ℚ) (8104884145205,8107368023276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317832783269/205579776000:ℚ) (25627812236825,25739713966446), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25741094508254,25854018788385)⟩,⟨powerIntervalFromScaled (787668087572512689/1000000000000000000:ℚ) (7052677325086,7056269557142), powerIntervalFromScaled (409503145776275889/500000000000000000:ℚ) (7466936203154,7470117617004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29904601691894,30056645778339), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30027663186222,30180906762592)⟩,⟨powerIntervalFromScaled (1215347033079412689/1000000000000000000:ℚ) (13296358121322,13301891752867), powerIntervalFromScaled (625847544486625889/500000000000000000:ℚ) (13881255720326,13887905895989)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (199/256:ℚ) (5789358599298,5803958787692)⟩ ![
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26208908404736,26326079995828), powerIntervalFromScaled (429003735933/274106368000:ℚ) (26315438431066,26433582693199)⟩,⟨powerIntervalFromScaled (209673552986090213/250000000000000000:ℚ) (7730987362769,7733889321941), powerIntervalFromScaled (173981259180883463/200000000000000000:ℚ) (8155497731968,8157923058214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25741094508254,25854018788385), powerIntervalFromScaled (106377362381/68526592000:ℚ) (25854645146758,25968596737011)⟩,⟨powerIntervalFromScaled (197978205574040213/250000000000000000:ℚ) (7108349162117,7111888202173), powerIntervalFromScaled (164681540057123463/200000000000000000:ℚ) (7525714858140,7528835224796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30027663186222,30180906762592), powerIntervalFromScaled (342672542951/205579776000:ℚ) (30150996127138,30305444204734)⟩,⟨powerIntervalFromScaled (305142422523240213/250000000000000000:ℚ) (13379909362463,13385600222645), powerIntervalFromScaled (251418489411583463/200000000000000000:ℚ) (13968782694636,13975603095406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5789358599298,5803958787692), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003735933/274106368000:ℚ) (26315438431066,26433582693199), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26422200561755,26541321635541)⟩,⟨powerIntervalFromScaled (210555577699076307/250000000000000000:ℚ) (7778611571220,7781461716251), powerIntervalFromScaled (436790991834931919/500000000000000000:ℚ) (8205960863319,8208327356282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106377362381/68526592000:ℚ) (25854645146758,25968596737011), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959)⟩,⟨powerIntervalFromScaled (199035745591376307/250000000000000000:ℚ) (7163967457422,7167452722303), powerIntervalFromScaled (413897305405831919/500000000000000000:ℚ) (7584444818681,7587503520748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (30150996127138,30305444204734), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30274600597072,30430258193966)⟩,⟨powerIntervalFromScaled (306444520100876307/250000000000000000:ℚ) (13463396604033,13469245334955), powerIntervalFromScaled (631237819756181919/500000000000000000:ℚ) (14056252619850,14063243936522)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (201/256:ℚ) (5916361739630,5930689113844)⟩ ![
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26422200561755,26541321635541), powerIntervalFromScaled (1291840603673/822319104000:ℚ) (26529194866425,26649296898146)⟩,⟨powerIntervalFromScaled (211433043874106491/250000000000000000:ℚ) (7826081380688,7828879456869), powerIntervalFromScaled (43861972364541549/50000000000000000:ℚ) (8256271463552,8258578851078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959), powerIntervalFromScaled (320431391017/205579776000:ℚ) (26082551874896,26198572392701)⟩,⟨powerIntervalFromScaled (200089635826481491/250000000000000000:ℚ) (7219530077616,7222960992999), powerIntervalFromScaled (41608349837316549/50000000000000000:ℚ) (7643123885534,7646120314795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30274600597072,30430258193966), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30398476678322,30555348819347)⟩,⟨powerIntervalFromScaled (307743044757031491/250000000000000000:ℚ) (13546817722046,13552824955300), powerIntervalFromScaled (63392231970546549/50000000000000000:ℚ) (14143663300566,14150826213072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5916361739630,5930689113844), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (1291840603673/822319104000:ℚ) (26529194866425,26649296898146), powerIntervalFromScaled (43141843387/27410636800:ℚ) (26636421414588,26757508556191)⟩,⟨powerIntervalFromScaled (849223779920836767/1000000000000000000:ℚ) (7873394808276,7876140569769), powerIntervalFromScaled (88087865860276453/100000000000000000:ℚ) (8306427471100,8308675490302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (26082551874896,26198572392701), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26196908139108,26313970288551)⟩,⟨powerIntervalFromScaled (804559480767936767/1000000000000000000:ℚ) (7275034903938,7278410904327), powerIntervalFromScaled (83652483183876453/100000000000000000:ℚ) (7701749873987,7704683431380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30398476678322,30555348819347), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30522624453055,30680716169795)⟩,⟨powerIntervalFromScaled (1236151961110536767/1000000000000000000:ℚ) (13630170603711,13636336960401), powerIntervalFromScaled (127319941996316453/100000000000000000:ℚ) (14231012552563,14238347729997)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (203/256:ℚ) (6044852074174,6058890682605)⟩ ![
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (26636421414588,26757508556191), powerIntervalFromScaled (1296669999547/822319104000:ℚ) (26743880275646,26865956684735)⟩,⟨powerIntervalFromScaled (170539419614423351/200000000000000000:ℚ) (7920549885110,7923243094908), powerIntervalFromScaled (442249794788462449/500000000000000000:ℚ) (8356426838417,8358615235631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26196908139108,26313970288551), powerIntervalFromScaled (321730694891/205579776000:ℚ) (26311533119553,26429641688663)⟩,⟨powerIntervalFromScaled (161749154104823351/200000000000000000:ℚ) (7330479832057,7333800360758), powerIntervalFromScaled (420434044984862449/500000000000000000:ℚ) (7760320613688,7763190709279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30522624453055,30680716169795), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30647044003310,30806360334091)⟩,⟨powerIntervalFromScaled (248263480383763351/200000000000000000:ℚ) (13713453147319,13719779238089), powerIntervalFromScaled (639269977256262449/500000000000000000:ℚ) (14318298202708,14325806303348)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6044852074174,6058890682605), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1296669999547/822319104000:ℚ) (26743880275646,26865956684735), powerIntervalFromScaled (324771174371/205579776000:ℚ) (26851571518893,26974641358721)⟩,⟨powerIntervalFromScaled (17123042081579443/20000000000000000:ℚ) (7967544656242,7970185086125), powerIntervalFromScaled (444051106159786097/500000000000000000:ℚ) (8406267531871,8408396062622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (26311533119553,26429641688663), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036)⟩,⟨powerIntervalFromScaled (16258347769393443/20000000000000000:ℚ) (7385862771934,7389127281031), powerIntervalFromScaled (422598372575536097/500000000000000000:ℚ) (7818833948493,7821640001456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30647044003310,30806360334091), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30771735410995,30932281400875)⟩,⟨powerIntervalFromScaled (24929369536907443/20000000000000000:ℚ) (13796663262167,13803149687227), powerIntervalFromScaled (641933108267486097/500000000000000000:ℚ) (14405518088859,14413199760196)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (205/256:ℚ) (6174832108290,6188565826555)⟩ ![
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (26851571518893,26974641358721), powerIntervalFromScaled (433833131807/274106368000:ℚ) (26959495213516,27083562652977)⟩,⟨powerIntervalFromScaled (171917754438903841/200000000000000000:ℚ) (8014377180531,8016964611030), powerIntervalFromScaled (445843249535243731/500000000000000000:ℚ) (8455947531634,8458015960593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26541589576670,26661805377510)⟩,⟨powerIntervalFromScaled (163414862124043841/200000000000000000:ℚ) (7441181647650,7444389597975), powerIntervalFromScaled (424755385761893731/500000000000000000:ℚ) (7877287736306,7880029174895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30771735410995,30932281400875), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30896698757888,31058479458652)⟩,⟨powerIntervalFromScaled (250321032280943841/200000000000000000:ℚ) (13879798868453,13886446217606), powerIntervalFromScaled (644589089818993731/500000000000000000:ℚ) (14492670059781,14500525938542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6174832108290,6188565826555), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (433833131807/274106368000:ℚ) (26959495213516,27083562652977), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27067651428592,27192720642214)⟩,⟨powerIntervalFromScaled (86300707679570759/100000000000000000:ℚ) (8061045530545,8063579750897), powerIntervalFromScaled (89525242220164499/100000000000000000:ℚ) (8505464831582,8507472932525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26541589576670,26661805377510), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766)⟩,⟨powerIntervalFromScaled (82121651311110759/100000000000000000:ℚ) (7496434397255,7499585258366), powerIntervalFromScaled (85381014335684499/100000000000000000:ℚ) (7935679848925,7938356110451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30896698757888,31058479458652), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31021934125638,31184954595786)⟩,⟨powerIntervalFromScaled (125672743123290759/100000000000000000:ℚ) (13962857897192,13969666749858), powerIntervalFromScaled (129447581755884499/100000000000000000:ℚ) (14579751975048,14587782687223)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (207/256:ℚ) (6306304326933,6319716859048)⟩ ![
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27067651428592,27192720642214), powerIntervalFromScaled (261265758259/164463820800:ℚ) (27176040233091,27302115401032)⟩,⟨powerIntervalFromScaled (108300874047652011/125000000000000000:ℚ) (8107547792445,8110028600554), powerIntervalFromScaled (898799954216346313/1000000000000000000:ℚ) (8554817439187,8556764994958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766), powerIntervalFromScaled (324329302639/205579776000:ℚ) (26772721939827,26895064209332)⟩,⟨powerIntervalFromScaled (103167996524452011/125000000000000000:ℚ) (7551618972609,7554712222763), powerIntervalFromScaled (858094835046346313/1000000000000000000:ℚ) (7994008171898,7996618702701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31021934125638,31184954595786), powerIntervalFromScaled (115956586149/68526592000:ℚ) (31147441595766,31311706900504)⟩,⟨powerIntervalFromScaled (157729407760727011/125000000000000000:ℚ) (14045838290119,14052809215363), powerIntervalFromScaled (1299759104163546313/1000000000000000000:ℚ) (14666761704960,14674967865825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6306304326933,6319716859048), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (261265758259/164463820800:ℚ) (27176040233091,27302115401032), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27284661695877,27411747003911)⟩,⟨powerIntervalFromScaled (869788493571301519/1000000000000000000:ℚ) (8153882065892,8156309268290), powerIntervalFromScaled (902329067747192523/1000000000000000000:ℚ) (8604003375413,8605890177883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (26772721939827,26895064209332), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579)⟩,⟨powerIntervalFromScaled (829456664244901519/1000000000000000000:ℚ) (7606733339244,7609768465372), powerIntervalFromScaled (862364821113992523/1000000000000000000:ℚ) (8052270604374,8054814859801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (31147441595766,31311706900504), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31273221249666,31438736460897)⟩,⟨powerIntervalFromScaled (1266928629838801519/1000000000000000000:ℚ) (14128737999614,14135871556174), powerIntervalFromScaled (1305028013445792523/1000000000000000000:ℚ) (14753697130457,14762079344600)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (209/256:ℚ) (6439271195018,6452346074556)⟩ ![
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27284661695877,27411747003911), powerIntervalFromScaled (1311158187169/822319104000:ℚ) (27393515885706,27521615525220)⟩,⟨powerIntervalFromScaled (218287888776523609/250000000000000000:ℚ) (8200046463942,8202419875745), powerIntervalFromScaled (14153745868054973/15625000000000000:ℚ) (8653020674623,8654846524646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579), powerIntervalFromScaled (325628606513/205579776000:ℚ) (27004930900269,27129418931723)⟩,⟨powerIntervalFromScaled (208388641436498609/250000000000000000:ℚ) (7661775476212,7664751973890), powerIntervalFromScaled (27081877381431821/31250000000000000:ℚ) (8110465058954,8112942503334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31273221249666,31438736460897), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31399273168604,31566043364921)⟩,⟨powerIntervalFromScaled (318001877621248609/250000000000000000:ℚ) (14211554988607,14218851724918), powerIntervalFromScaled (40946328735175571/31250000000000000:ℚ) (14840556143033,14849115004380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6439271195018,6452346074556), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (1311158187169/822319104000:ℚ) (27393515885706,27521615525220), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27502602871227,27631721039215)⟩,⟨powerIntervalFromScaled (876496151844496973/1000000000000000000:ℚ) (8246039112947,8248358557813), powerIntervalFromScaled (454665965265257579/500000000000000000:ℚ) (8701867384485,8703632091863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (27004930900269,27129418931723), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825)⟩,⟨powerIntervalFromScaled (837637653300796973/1000000000000000000:ℚ) (7716743375937,7719660749362), powerIntervalFromScaled (435430287545757579/500000000000000000:ℚ) (8168589461569,8170999568182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31399273168604,31566043364921), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31525597433716,31693627700392)⟩,⟨powerIntervalFromScaled (1277071880134296973/1000000000000000000:ℚ) (14294287230495,14301747684718), powerIntervalFromScaled (657761298324107579/500000000000000000:ℚ) (14927336644653,14936072736494)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (211/256:ℚ) (6573735157770,6586455749005)⟩ ![
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27502602871227,27631721039215), powerIntervalFromScaled (438662527681/274106368000:ℚ) (27611922720984,27742063620036)⟩,⟨powerIntervalFromScaled (175964451752631031/200000000000000000:ℚ) (8291858152457,8294123462549), powerIntervalFromScaled (456402812843394557/500000000000000000:ℚ) (8750541565860,8752244949300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825), powerIntervalFromScaled (108975970129/68526592000:ℚ) (27238217146916,27364870289792)⟩,⟨powerIntervalFromScaled (168341180725091031/200000000000000000:ℚ) (7771635044088,7774492806050), powerIntervalFromScaled (437543146331194557/500000000000000000:ℚ) (8226641751317,8228984002378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31525597433716,31693627700392), powerIntervalFromScaled (70093673239/41115955200:ℚ) (31652194126016,31821489554995)⟩,⟨powerIntervalFromScaled (256424343002411031/200000000000000000:ℚ) (14376932709056,14384557409104), powerIntervalFromScaled (660374109591344557/500000000000000000:ℚ) (15014036547670,15022950442683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6573735157770,6586455749005), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (438662527681/274106368000:ℚ) (27611922720984,27742063620036), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27721475503415,27852643341712)⟩,⟨powerIntervalFromScaled (883129850955643977/1000000000000000000:ℚ) (8337501735131,8339712751071), powerIntervalFromScaled (91626079416463487/100000000000000000:ℚ) (8799041292731,8800683179801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (27238217146916,27364870289792), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380)⟩,⟨powerIntervalFromScaled (845759293548843977/1000000000000000000:ℚ) (7826448499430,7829246171287), powerIntervalFromScaled (87929720393143487/100000000000000000:ℚ) (8284619880358,8286893766983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (31652194126016,31821489554995), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31779063326388,31949629016276)⟩,⟨powerIntervalFromScaled (1287156991458843977/1000000000000000000:ℚ) (14459489418381,14467278881943), powerIntervalFromScaled (132595936162103487/100000000000000000:ℚ) (15100653774743,15109746035022)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27721475503415,27852643341712), powerIntervalFromScaled (12972859577/8061952000:ℚ) (27941280139524,28074514503178)⟩,⟨powerIntervalFromScaled (219677703442212943/250000000000000000:ℚ) (8276538420018,8278821871374), powerIntervalFromScaled (727189712288921/781250000000000:ℚ) (9004092801402,9005470410905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666)⟩,⟨powerIntervalFromScaled (210522427537412943/250000000000000000:ℚ) (7776819981803,7779672083750), powerIntervalFromScaled (699501480998921/781250000000000:ℚ) (8506986454653,8508992695107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31779063326388,31949629016276), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32033619574261,32206741108394)⟩,⟨powerIntervalFromScaled (321117399016537943/250000000000000000:ℚ) (14415409226267,14423110630197), powerIntervalFromScaled (1050019915821421/781250000000000:ℚ) (15402154376907,15411873141686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (12972859577/8061952000:ℚ) (27941280139524,28074514503178), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28162017324956,28297335113593)⟩,⟨powerIntervalFromScaled (442574689676746059/500000000000000000:ℚ) (8365409458328,8367587097923), powerIntervalFromScaled (468833887545982131/500000000000000000:ℚ) (9101410626918,9102660420307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669)⟩,⟨powerIntervalFromScaled (425019079193796059/500000000000000000:ℚ) (7884443118874,7887176604456), powerIntervalFromScaled (451882198549782131/500000000000000000:ℚ) (8624033348285,8625895292728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32033619574261,32206741108394), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32289266821910,32464964674445)⟩,⟨powerIntervalFromScaled (647191661413596059/500000000000000000:ℚ) (14578230147053,14586257797323), powerIntervalFromScaled (677215365588582131/500000000000000000:ℚ) (15576655609217,15586740936923)⟩⟩])

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28162017324956,28297335113593), powerIntervalFromScaled (666445234301/411159552000:ℚ) (28383687603442,28521105761151)⟩,⟨powerIntervalFromScaled (891513367658304749/1000000000000000000:ℚ) (8453545715428,8455617059852), powerIntervalFromScaled (472229108199063263/500000000000000000:ℚ) (9197997371923,9199118810859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953)⟩,⟨powerIntervalFromScaled (857926674259204749/1000000000000000000:ℚ) (7991716419678,7994329544808), powerIntervalFromScaled (456053657589163263/500000000000000000:ℚ) (8740749786749,8742465538473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32289266821910,32464964674445), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32546005711915,32724300409996)⟩,⟨powerIntervalFromScaled (1304238317353704749/1000000000000000000:ℚ) (14740657058643,14749012817386), powerIntervalFromScaled (682388840641313263/500000000000000000:ℚ) (15750793001803,15761246980327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (666445234301/411159552000:ℚ) (28383687603442,28521105761151), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28606291517055,28745827032276)⟩,⟨powerIntervalFromScaled (44890129268725249/50000000000000000:ℚ) (8540933099194,8542897730129), powerIntervalFromScaled (95117394601799097/100000000000000000:ℚ) (9293838168844,9294830784506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684)⟩,⟨powerIntervalFromScaled (43287753908760249/50000000000000000:ℚ) (8098624693980,8101115781303), powerIntervalFromScaled (92039045505879097/100000000000000000:ℚ) (8857119937736,8858687670510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32546005711915,32724300409996), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32803836884876,32984749008496)⟩,⟨powerIntervalFromScaled (65701719811090249/50000000000000000:ℚ) (14902674449662,14911360098995), powerIntervalFromScaled (137506614363999097/100000000000000000:ℚ) (15924550361889,15935374995235)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28606291517055,28745827032276), powerIntervalFromScaled (26850985207/16446382080:ℚ) (28829829606222,28971499511628)⟩,⟨powerIntervalFromScaled (226004210232254751/250000000000000000:ℚ) (8627557717249,8629415280789), powerIntervalFromScaled (478907378099183191/500000000000000000:ℚ) (9388918349073,9389781741495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640)⟩,⟨powerIntervalFromScaled (218380798055754751/250000000000000000:ℚ) (8205152946803,8207520385256), powerIntervalFromScaled (464306811849783191/500000000000000000:ℚ) (8973128162370,8974546120006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32803836884876,32984749008496), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33062760979429,33246311161291)⟩,⟨powerIntervalFromScaled (330942844427779751/250000000000000000:ℚ) (15064266964587,15073284207049), powerIntervalFromScaled (692647960582333191/500000000000000000:ℚ) (16097911652452,16109108861152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (26850985207/16446382080:ℚ) (28829829606222,28971499511628), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29054302409733,29198123782120)⟩,⟨powerIntervalFromScaled (91015594445433411/100000000000000000:ℚ) (8713405874414,8715156080383), powerIntervalFromScaled (964380441031392647/1000000000000000000:ℚ) (9483223440495,9483957277892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233)⟩,⟨powerIntervalFromScaled (88123084013713411/100000000000000000:ℚ) (8311286374782,8313528619148), powerIntervalFromScaled (936776629842692647/1000000000000000000:ℚ) (9088759011681,9090025507607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33062760979429,33246311161291), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33322778632253,33508987557640)⟩,⟨powerIntervalFromScaled (133344908177503411/100000000000000000:ℚ) (15225419401497,15234769860488), powerIntervalFromScaled (1395466818583392647/1000000000000000000:ℚ) (16270860990008,16282432611550)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29054302409733,29198123782120), powerIntervalFromScaled (225368008683/137053184000:ℚ) (29279710464752,29425700424927)⟩,⟨powerIntervalFromScaled (36648788310303913/40000000000000000:ℚ) (8798464070246,8800106691513), powerIntervalFromScaled (48543539821063587/50000000000000000:ℚ) (9576739165068,9577343183164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523)⟩,⟨powerIntervalFromScaled (35555113890763913/40000000000000000:ℚ) (8417010362638,8419125933097), powerIntervalFromScaled (47243964199043587/50000000000000000:ℚ) (9203997223189,9205110640013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33322778632253,33508987557640), powerIntervalFromScaled (1440852581/822319104:ℚ) (33583890478090,33772778884723)⟩,⟨powerIntervalFromScaled (53722693200383913/40000000000000000:ℚ) (15386116709855,15395801930078), powerIntervalFromScaled (70278932120043587/50000000000000000:ℚ) (16443382642439,16455330431690)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (225368008683/137053184000:ℚ) (29279710464752,29425700424927), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29506054306828,29654230019497)⟩,⟨powerIntervalFromScaled (115275993036577939/125000000000000000:ℚ) (8882718996698,8884253868485), powerIntervalFromScaled (977285620053003023/1000000000000000000:ℚ) (9669451436514,9669925437863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238)⟩,⟨powerIntervalFromScaled (112058005069940439/125000000000000000:ℚ) (8522310479816,8524297961492), powerIntervalFromScaled (952921398327103023/1000000000000000000:ℚ) (9318827717640,9319786506712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33583890478090,33772778884723), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33846097149754,34037685827660)⟩,⟨powerIntervalFromScaled (169078243203302939/125000000000000000:ℚ) (15546343988415,15556365436323), powerIntervalFromScaled (1415631200869303023/1000000000000000000:ℚ) (16615461026921,16627786656552)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29506054306828,29654230019497), powerIntervalFromScaled (680933421923/411159552000:ℚ) (29733334469906,29883713143562)⟩,⟨powerIntervalFromScaled (116015058641374227/125000000000000000:ℚ) (8966157535836,8967584555029), powerIntervalFromScaled (983624711361456849/1000000000000000000:ℚ) (9761346358089,9761690211396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785)⟩,⟨powerIntervalFromScaled (112998656063774227/125000000000000000:ℚ) (8627172477236,8629030519743), powerIntervalFromScaled (960902786783756849/1000000000000000000:ℚ) (9433235595847,9434038276820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33846097149754,34037685827660), powerIntervalFromScaled (181405876499/102789888000:ℚ) (34109399278144,34303709069524)⟩,⟨powerIntervalFromScaled (170265594177949227/125000000000000000:ℚ) (15706086483147,15716445547384), powerIntervalFromScaled (1425624303957656849/1000000000000000000:ℚ) (16787080707891,16799785768807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (680933421923/411159552000:ℚ) (29733334469906,29883713143562), powerIntervalFromScaled (11389135331/6852659200:ℚ) (29961551486337,30114150373152)⟩,⟨powerIntervalFromScaled (186791419786971129/200000000000000000:ℚ) (9048766757671,9050085882121), powerIntervalFromScaled (989887871502439701/1000000000000000000:ℚ) (9852410220454,9852623859891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274)⟩,⟨powerIntervalFromScaled (182290660231391129/200000000000000000:ℚ) (8731582284177,8733309601164), powerIntervalFromScaled (968823264914639701/1000000000000000000:ℚ) (9547206135686,9547851296068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (34109399278144,34303709069524), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34373797492258,34570849291351)⟩,⟨powerIntervalFromScaled (274312715951731129/200000000000000000:ℚ) (15865329585254,15876027577104), powerIntervalFromScaled (1435557763322339701/1000000000000000000:ℚ) (16958226395091,16971312396867)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (29961551486337,30114150373152), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30420798200759,30577889444566)⟩,⟨powerIntervalFromScaled (922486507823788091/1000000000000000000:ℚ) (8886644587422,8888174410500), powerIntervalFromScaled (1019309619518557179/1000000000000000000:ℚ) (10283331332528,10283750940030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090)⟩,⟨powerIntervalFromScaled (901624885937088091/1000000000000000000:ℚ) (8594181932763,8596080899244), powerIntervalFromScaled (1001604768770957179/1000000000000000000:ℚ) (10023451601318,10023485891423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34373797492258,34570849291351), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34905884684210,35108483388951)⟩,⟨powerIntervalFromScaled (1363711108415888091/1000000000000000000:ℚ) (15732814547487,15743230334453), powerIntervalFromScaled (1472369013957057179/1000000000000000000:ℚ) (17597205493793,17611735892179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30420798200759,30577889444566), powerIntervalFromScaled (86625863951/51394944000:ℚ) (30883798677419,31045451808309)⟩,⟨powerIntervalFromScaled (466718989872392527/500000000000000000:ℚ) (9041409651993,9042738430158), powerIntervalFromScaled (257911434874569357/250000000000000000:ℚ) (10465642210721,10466337874231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125)⟩,⟨powerIntervalFromScaled (457952510889992527/500000000000000000:ℚ) (8794043447782,8795691690017), powerIntervalFromScaled (254340224844969357/250000000000000000:ℚ) (10254624499057,10255001067213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34905884684210,35108483388951), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35442363720025,35650593528567)⟩,⟨powerIntervalFromScaled (690973314044942527/500000000000000000:ℚ) (16041086899978,16052161682612), powerIntervalFromScaled (373039977881019357/250000000000000000:ℚ) (17943808096763,17959136270708)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (30883798677419,31045451808309), powerIntervalFromScaled (116306051247/68526592000:ℚ) (31350557118797,31516842012380)⟩,⟨powerIntervalFromScaled (94408208753288831/100000000000000000:ℚ) (9192638905840,9193767504504), powerIntervalFromScaled (260918812116997973/250000000000000000:ℚ) (10644392013836,10645362851923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006)⟩,⟨powerIntervalFromScaled (92993696412058831/100000000000000000:ℚ) (8991841744747,8993235336427), powerIntervalFromScaled (258217696732647973/250000000000000000:ℚ) (10483801820546,10484525237161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35442363720025,35650593528567), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35983239564477,36197185086592)⟩,⟨powerIntervalFromScaled (139993859179348831/100000000000000000:ℚ) (16347084805352,16358822297493), powerIntervalFromScaled (377927388972297973/250000000000000000:ℚ) (18288271943231,18304402680745)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (116306051247/68526592000:ℚ) (31350557118797,31516842012380), powerIntervalFromScaled (10333319167/6046464000:ℚ) (31821077702843,31992064578548)⟩,⟨powerIntervalFromScaled (954417443341706231/1000000000000000000:ℚ) (9340238865598,9341168594268), powerIntervalFromScaled (211079325192844949/200000000000000000:ℚ) (10819478973768,10820723605022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041)⟩,⟨powerIntervalFromScaled (943719429690506231/1000000000000000000:ℚ) (9187473288562,9188608784973), powerIntervalFromScaled (209626604642704949/200000000000000000:ℚ) (10710873389811,10711947696126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35983239564477,36197185086592), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36528517153079,36748263408108)⟩,⟨powerIntervalFromScaled (1417685687909706231/1000000000000000000:ℚ) (16650698955385,16663102281203), powerIntervalFromScaled (306203301784044949/200000000000000000:ℚ) (18630480465118,18647417917100)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (31821077702843,31992064578548), powerIntervalFromScaled (70749509923/41115955200:ℚ) (32295364583291,32471124002683)⟩,⟨powerIntervalFromScaled (15069416900044973/15625000000000000:ℚ) (9484118848517,9484851449248), powerIntervalFromScaled (533404188018983809/500000000000000000:ℚ) (10990804076585,10992320630903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699)⟩,⟨powerIntervalFromScaled (14957049322651223/15625000000000000:ℚ) (9380837093499,9381711523863), powerIntervalFromScaled (531573111819783809/500000000000000000:ℚ) (10935731533867,10937160249381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36528517153079,36748263408108), powerIntervalFromScaled (31425341301/17131648000:ℚ) (37078201392461,37303833807288)⟩,⟨powerIntervalFromScaled (22424791041038723/15625000000000000:ℚ) (16951822159357,16964893860715), powerIntervalFromScaled (775039678249233809/500000000000000000:ℚ) (18970319208936,18988066896261)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (70749509923/41115955200:ℚ) (32295364583291,32471124002683), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (487078229164437231/500000000000000000:ℚ) (9624190923222,9624728558979), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (485265451951337231/500000000000000000:ℚ) (9571834651284,9572445511023), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (37078201392461,37303833807288), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (726220069622937231/500000000000000000:ℚ) (17250349295366,17264091339232), powerIntervalFromScaled (1568896707750102483/1000000000000000000:ℚ) (19307675787893,19326236608556)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T10Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T10Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T10Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T10Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T10Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T10Pack4Fast.wy smallRowParametersB6T10Pack4Fast.wz smallRowParametersB6T10Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T11Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(7059056273129/8000000000000:ℚ),(4217672273129/8000000000000:ℚ),(-13069/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (177275061544955673/200000000000000000:ℚ) (8382364866131,8384522161590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (559686231/2141456000:ℚ) (543752121204,551097713949)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348), powerIntervalFromScaled (7463809213/25697472000:ℚ) (683694644412,692199811472)⟩,⟨powerIntervalFromScaled (806142313293988151/1000000000000000000:ℚ) (7295982919371,7299338033739), powerIntervalFromScaled (112233518648209323/125000000000000000:ℚ) (8541845591754,8543809101501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410)⟩,⟨powerIntervalFromScaled (733455628100188151/1000000000000000000:ℚ) (6353995779675,6358199387437), powerIntervalFromScaled (104926409048309323/125000000000000000:ℚ) (7740659141298,7743550612276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (543752121204,551097713949), powerIntervalFromScaled (663312269/2055797760:ℚ) (858935757374,868706970531)⟩,⟨powerIntervalFromScaled (788491597388088151/1000000000000000000:ℚ) (7063467238231,7067049210862), powerIntervalFromScaled (110720865947234323/125000000000000000:ℚ) (8373949204583,8376116603919)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (683694644412,692199811472), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722)⟩,⟨powerIntervalFromScaled (836194150867809201/1000000000000000000:ℚ) (7697296251886,7700234608325), powerIntervalFromScaled (185018849499271719/200000000000000000:ℚ) (8923420148286,8924902551738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527)⟩,⟨powerIntervalFromScaled (749352505887309201/1000000000000000000:ℚ) (6556476351940,6560513785710), powerIntervalFromScaled (170566813106391719/200000000000000000:ℚ) (7922411232476,7925102359500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (858935757374,868706970531), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1252791137070,1264840937561)⟩,⟨powerIntervalFromScaled (812101201783909201/1000000000000000000:ℚ) (7375016594794,7378292122535), powerIntervalFromScaled (181514027240031719/200000000000000000:ℚ) (8677213595626,8679009212824)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1204279097207,1216083591860)⟩,⟨powerIntervalFromScaled (870532344432782913/1000000000000000000:ℚ) (8164085724576,8166501070406), powerIntervalFromScaled (915242174271479593/1000000000000000000:ℚ) (8784734247891,8786394316499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366)⟩,⟨powerIntervalFromScaled (776487403982182913/1000000000000000000:ℚ) (6906702003860,6910430655391), powerIntervalFromScaled (828778776502279593/1000000000000000000:ℚ) (7597640208759,7600684964756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1252791137070,1264840937561), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1479974363266,1493062218228)⟩,⟨powerIntervalFromScaled (842834481795982913/1000000000000000000:ℚ) (7786884408506,7789725509489), powerIntervalFromScaled (891279584142879593/1000000000000000000:ℚ) (8450302827814,8452378107069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1204279097207,1216083591860), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665)⟩,⟨powerIntervalFromScaled (436377466106290517/500000000000000000:ℚ) (8194597773691,8196977554033), powerIntervalFromScaled (114611771543014613/125000000000000000:ℚ) (8807941131933,8809571691900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836)⟩,⟨powerIntervalFromScaled (385714632297740517/500000000000000000:ℚ) (6840980984033,6844769592486), powerIntervalFromScaled (102899372152664613/125000000000000000:ℚ) (7522870693233,7525994029264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1479974363266,1493062218228), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1727689427386,1741725293095)⟩,⟨powerIntervalFromScaled (420596552334790517/500000000000000000:ℚ) (7764709223612,7767574538121), powerIntervalFromScaled (111165580717277113/125000000000000000:ℚ) (8423200657153,8425308750488)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023)⟩,⟨powerIntervalFromScaled (435422725197671109/500000000000000000:ℚ) (8168381914461,8170792262595), powerIntervalFromScaled (91446080112066269/100000000000000000:ℚ) (8773764451394,8775438437548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339)⟩,⟨powerIntervalFromScaled (381082871531871109/500000000000000000:ℚ) (6721135900925,6725031468770), powerIntervalFromScaled (81344314377646269/100000000000000000:ℚ) (7392852122495,7396109518805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1727689427386,1741725293095), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1996186951793,2011064925623)⟩,⟨powerIntervalFromScaled (417579168767671109/500000000000000000:ℚ) (7683351161645,7686304520474), powerIntervalFromScaled (88302244271736269/100000000000000000:ℚ) (8336018294841,8338231081102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531)⟩,⟨powerIntervalFromScaled (172963833343647291/200000000000000000:ℚ) (8085819811156,8088325624398), powerIntervalFromScaled (907960228482030903/1000000000000000000:ℚ) (8682670470370,8684459254764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859)⟩,⟨powerIntervalFromScaled (149743154497087291/200000000000000000:ℚ) (6548327623302,6552371922540), powerIntervalFromScaled (799545790373230903/1000000000000000000:ℚ) (7208807132006,7212248584878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1996186951793,2011064925623), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2285703606661,2301302656857)⟩,⟨powerIntervalFromScaled (164948653697127291/200000000000000000:ℚ) (7543579537275,7546681217008), powerIntervalFromScaled (872388699384930903/1000000000000000000:ℚ) (8189567591211,8191953246249)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854)⟩,⟨powerIntervalFromScaled (165270446354648469/200000000000000000:ℚ) (7565118965496,7568198032481), powerIntervalFromScaled (11365806407531213/12500000000000000:ℚ) (8700923559873,8702689452451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644)⟩,⟨powerIntervalFromScaled (139041067678848469/200000000000000000:ℚ) (5875127697338,5879686324262), powerIntervalFromScaled (9917235564722463/12500000000000000:ℚ) (7127608948399,7131129438424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2285703606661,2301302656857), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2928680597530,2945301392325)⟩,⟨powerIntervalFromScaled (155339991025228469/200000000000000000:ℚ) (6909468057501,6913194165534), powerIntervalFromScaled (10866164073661213/12500000000000000:ℚ) (8147089177161,8149524262530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699)⟩,⟨powerIntervalFromScaled (158027735175606097/200000000000000000:ℚ) (7085063489047,7088624855114), powerIntervalFromScaled (218007196695827149/250000000000000000:ℚ) (8184625168978,8187016591834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959)⟩,⟨powerIntervalFromScaled (128741037550406097/200000000000000000:ℚ) (5249478727215,5254414633909), powerIntervalFromScaled (185247714179702149/250000000000000000:ℚ) (6449722359882,6453848559450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2928680597530,2945301392325), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3658289479495,3675281525914)⟩,⟨powerIntervalFromScaled (145966368551306097/200000000000000000:ℚ) (6308121268135,6312361228872), powerIntervalFromScaled (205612167792402149/250000000000000000:ℚ) (7512895070545,7516028808971)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (411071353781112769/500000000000000000:ℚ) (7508806568484,7511944564752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (337846119272612769/500000000000000000:ℚ) (5635455058166,5640170285860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3658289479495,3675281525914), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5383384509277,5398769385932)⟩,⟨powerIntervalFromScaled (575179803643827943/1000000000000000000:ℚ) (4452476174802,4457733035905), powerIntervalFromScaled (380930526025362769/500000000000000000:ℚ) (6717205416910,6721104440204)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213)⟩,⟨powerIntervalFromScaled (2819805520787/10000000000000:ℚ) (1569245847831,1573489789420), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (195886748063/5000000000000:ℚ) (87430385071,88036771674), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5383384509277,5398769385932), powerIntervalFromScaled (4269709643/4282912000:ℚ) (9933228932212,9933535608153)⟩,⟨powerIntervalFromScaled (1343364391847/10000000000000:ℚ) (530371117892,532647432709), powerIntervalFromScaled (129162290942731531/200000000000000000:ℚ) (5274626790753,5279549547221)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534964130493011849/1000000000000000000:ℚ) (4004506884505,4009854883293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (498512344160730903/1000000000000000000:ℚ) (3611694962543,3617062913651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/4282912000:ℚ) (9933228932212,9933535608153), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15972804586672,16007472264375)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (417374621001730903/1000000000000000000:ℚ) (2785118305510,2790315065921)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16805104937422,16845540032468)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61255850493155673/200000000000000000:ℚ) (1770961214721,1775437557212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412)⟩,⟨powerIntervalFromScaled (14157744160954209/100000000000000000:ℚ) (572711303233,575104920265), powerIntervalFromScaled (130573229352035673/200000000000000000:ℚ) (5359133666048,5364010957287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15972804586672,16007472264375), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19573948631519,19634905138609)⟩,⟨powerIntervalFromScaled (6099779295564209/100000000000000000:ℚ) (167093496962,168093547915), powerIntervalFromScaled (117043152615975673/200000000000000000:ℚ) (4566589236352,4571812102314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16805104937422,16845540032468), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9994577901493139/20000000000000000:ℚ) (3624596572960,3629964823113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757)⟩,⟨powerIntervalFromScaled (58207846168292221/200000000000000000:ℚ) (1643542533884,1647876237002), powerIntervalFromScaled (17635814544171139/20000000000000000:ℚ) (8319012757023,8321245810020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19573948631519,19634905138609), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23570834104364,23664585903839)⟩,⟨powerIntervalFromScaled (44782984293312221/200000000000000000:ℚ) (1119942051800,1123523421071), powerIntervalFromScaled (16641836382335139/20000000000000000:ℚ) (7642113764794,7645111271606)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22140844779292,22222468973039)⟩,⟨powerIntervalFromScaled (179635196867501519/1000000000000000000:ℚ) (811338871132,814316091530), powerIntervalFromScaled (98101440058319511/200000000000000000:ℚ) (3527164043753,3532528361569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252)⟩,⟨powerIntervalFromScaled (558539409351701519/1000000000000000000:ℚ) (4265295348983,4270598686776), powerIntervalFromScaled (178098144782579511/200000000000000000:ℚ) (8439363196003,8441451735730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23570834104364,23664585903839), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25719410634583,25832139003138)⟩,⟨powerIntervalFromScaled (509267880698601519/1000000000000000000:ℚ) (3726260996367,3731629278744), powerIntervalFromScaled (170294840660299511/200000000000000000:ℚ) (7903937242187,7906649012630)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22140844779292,22222468973039), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852)⟩,⟨powerIntervalFromScaled (24125746176133411/100000000000000000:ℚ) (1249085637537,1252880567909), powerIntervalFromScaled (8954378783104973/15625000000000000:ℚ) (4428719122603,4433982528452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176)⟩,⟨powerIntervalFromScaled (63777995053253411/100000000000000000:ℚ) (5178937932923,5183909786427), powerIntervalFromScaled (15485984157048723/15625000000000000:ℚ) (9870108473295,9870296663070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25719410634583,25832139003138), powerIntervalFromScaled (41369943763/25697472000:ℚ) (27968951294339,28102446386371)⟩,⟨powerIntervalFromScaled (59911404729043411/100000000000000000:ℚ) (4726118890465,4731287285179), powerIntervalFromScaled (30122588177206821/31250000000000000:ℚ) (9476640838449,9477383763430)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854)⟩,⟨powerIntervalFromScaled (150464797363342527/500000000000000000:ℚ) (1725891401950,1730318872385), powerIntervalFromScaled (32696103835698587/50000000000000000:ℚ) (5371818985255,5376689283299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351)⟩,⟨powerIntervalFromScaled (357589541081092527/500000000000000000:ℚ) (6123704839030,6128085997685), powerIntervalFromScaled (54504897198183587/50000000000000000:ℚ) (11343073268847,11345161144735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (27968951294339,28102446386371), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30320085260519,30476188537409)⟩,⟨powerIntervalFromScaled (344126644551392527/500000000000000000:ℚ) (5789376123515,5793992448005), powerIntervalFromScaled (53795980383473587/50000000000000000:ℚ) (11128199467645,11129936918265)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27195229288840,27321482760713)⟩,⟨powerIntervalFromScaled (433329002291906231/1000000000000000000:ℚ) (2942238198648,2947492223430), powerIntervalFromScaled (156034830825322973/250000000000000000:ℚ) (5017697592151,5022746321385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613)⟩,⟨powerIntervalFromScaled (865410816836806231/1000000000000000000:ℚ) (8093913859665,8096410367991), powerIntervalFromScaled (267358349622822973/250000000000000000:ℚ) (11030333606686,11031913458209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30320085260519,30476188537409), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31533940894755,31702054469947)⟩,⟨powerIntervalFromScaled (851370257513906231/1000000000000000000:ℚ) (7902525680243,7905239025425), powerIntervalFromScaled (265549123556172973/250000000000000000:ℚ) (10921463476709,10922869501251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27195229288840,27321482760713), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (232071464441887231/500000000000000000:ℚ) (3253297950539,3258629824576), powerIntervalFromScaled (330329472789133809/500000000000000000:ℚ) (5452974747512,5457799276988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (452589703196437231/500000000000000000:ℚ) (8643794176807,8645631530842), powerIntervalFromScaled (557549225638883809/500000000000000000:ℚ) (11725099488665,11727825022957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31533940894755,31702054469947), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (449007044737637231/500000000000000000:ℚ) (8543876844782,8545837858200), powerIntervalFromScaled (557549225638883809/500000000000000000:ℚ) (11725099488665,11727825022957)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T11Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T11Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1498227401988,1511391296026)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577)⟩,⟨powerIntervalFromScaled (61644505091392221/200000000000000000:ℚ) (1787423695292,1791917469290), powerIntervalFromScaled (11642554194175139/20000000000000000:ℚ) (4531379501477,4536613305049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432), powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117)⟩,⟨powerIntervalFromScaled (74006536300592221/200000000000000000:ℚ) (2335345992261,2340304561853), powerIntervalFromScaled (12769837117001139/20000000000000000:ℚ) (5187397294541,5192364910778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1498227401988,1511391296026), powerIntervalFromScaled (772306339/1511616000:ℚ) (2328710058129,2344401215009)⟩,⟨powerIntervalFromScaled (57491987362752221/200000000000000000:ℚ) (1614056303731,1618354982638), powerIntervalFromScaled (11423809770681139/20000000000000000:ℚ) (4407370523436,4412639652062)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2551120812463,2567231212109)⟩,⟨powerIntervalFromScaled (46237421307754209/100000000000000000:ℚ) (3235177042217,3240505613320), powerIntervalFromScaled (591973134371259183/1000000000000000000:ℚ) (4643936317453,4649133770760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1928927979369,1943611621701)⟩,⟨powerIntervalFromScaled (52473617211834209/100000000000000000:ℚ) (3892996916443,3898356543562), powerIntervalFromScaled (653581419922259183/1000000000000000000:ℚ) (5367725498642,5372598058130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2328710058129,2344401215009), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2818533296529,2835029779472)⟩,⟨powerIntervalFromScaled (43559435634124209/100000000000000000:ℚ) (2964767837962,2970029054823), powerIntervalFromScaled (571258408866159183/1000000000000000000:ℚ) (4408137255600,4413406181298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2551120812463,2567231212109), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (249112905045228563/500000000000000000:ℚ) (3608658366972,3614026237932), powerIntervalFromScaled (124398633594535673/200000000000000000:ℚ) (4992476064691,4997536141959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1928927979369,1943611621701), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (279867308155078563/500000000000000000:ℚ) (4278654741833,4283955153306), powerIntervalFromScaled (136842490256415673/200000000000000000:ℚ) (5739717238443,5744366131075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2818533296529,2835029779472), powerIntervalFromScaled (51813019/85658240:ℚ) (3359103306515,3376032842979)⟩,⟨powerIntervalFromScaled (232329556430828563/500000000000000000:ℚ) (3258592411119,3263925222360), powerIntervalFromScaled (119050383913215673/200000000000000000:ℚ) (4681614197911,4686798589805)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3276216460091,3293107393508)⟩,⟨powerIntervalFromScaled (546051555090388151/1000000000000000000:ℚ) (4126506746618,4131836840358), powerIntervalFromScaled (303743671080245103/500000000000000000:ℚ) (4823063605801,4828195046653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2671381372478,2687680642455)⟩,⟨powerIntervalFromScaled (606594230195688151/1000000000000000000:ℚ) (4812693644568,4817829174985), powerIntervalFromScaled (334455152359545103/500000000000000000:ℚ) (5552897866941,5557663628386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3359103306515,3376032842979), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3648639830093,3665631672035)⟩,⟨powerIntervalFromScaled (508799127237688151/1000000000000000000:ℚ) (3721244364362,3726612740942), powerIntervalFromScaled (286971168876995103/500000000000000000:ℚ) (4438469078325,4443729820615)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3276216460091,3293107393508), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007)⟩,⟨powerIntervalFromScaled (138131022245475783/250000000000000000:ℚ) (4198260407439,4203577503962), powerIntervalFromScaled (76565061711146823/125000000000000000:ℚ) (4881635596728,4886743330534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2671381372478,2687680642455), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083)⟩,⟨powerIntervalFromScaled (152933675943575783/250000000000000000:ℚ) (4872476439859,4877587948726), powerIntervalFromScaled (84125500306309323/125000000000000000:ℚ) (5602684761899,5607420260910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3648639830093,3665631672035), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3951123086663,3968066938416)⟩,⟨powerIntervalFromScaled (127847295885250783/250000000000000000:ℚ) (3748990043467,3754357775830), powerIntervalFromScaled (71909769586121823/125000000000000000:ℚ) (4453590049420,4458846599123)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107)⟩,⟨powerIntervalFromScaled (555459342629309201/1000000000000000000:ℚ) (4230928994825,4236239579637), powerIntervalFromScaled (614028684394264319/1000000000000000000:ℚ) (4899230289181,4904330700871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359)⟩,⟨powerIntervalFromScaled (612967591404109201/1000000000000000000:ℚ) (4886849390872,4891954964556), powerIntervalFromScaled (673205226521164319/1000000000000000000:ℚ) (5605135640826,5609869633397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3951123086663,3968066938416), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4266634125100,4283414259837)⟩,⟨powerIntervalFromScaled (510243869556309201/1000000000000000000:ℚ) (3736712956153,3742081010641), powerIntervalFromScaled (572890033592764319/1000000000000000000:ℚ) (4426568854350,4431832843413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688)⟩,⟨powerIntervalFromScaled (277439063999199379/500000000000000000:ℚ) (4224453870585,4229765775375), powerIntervalFromScaled (122407137624531719/200000000000000000:ℚ) (4875984066247,4881094132365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543)⟩,⟨powerIntervalFromScaled (305154768156449379/500000000000000000:ℚ) (4855878603102,4860996888994), powerIntervalFromScaled (133906614484331719/200000000000000000:ℚ) (5560462794661,5565223999618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4266634125100,4283414259837), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4595251604257,4611746997679)⟩,⟨powerIntervalFromScaled (252691349699649379/500000000000000000:ℚ) (3684746198492,3690114962702), powerIntervalFromScaled (113360059885511719/200000000000000000:ℚ) (4357900659817,4363182468807)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430)⟩,⟨powerIntervalFromScaled (550803091475782913/1000000000000000000:ℚ) (4179143470517,4184464205826), powerIntervalFromScaled (606567482984579593/1000000000000000000:ℚ) (4812383190506,4817518842854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812)⟩,⟨powerIntervalFromScaled (603779205137582913/1000000000000000000:ℚ) (4780054530360,4785202719619), powerIntervalFromScaled (662009059523079593/1000000000000000000:ℚ) (5469285171156,5474100288912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4595251604257,4611746997679), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4937051943065,4953136399448)⟩,⟨powerIntervalFromScaled (496827063673982913/1000000000000000000:ℚ) (3593846513908,3599213940448), powerIntervalFromScaled (557033537424179593/1000000000000000000:ℚ) (4248482341747,4253789275634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487)⟩,⟨powerIntervalFromScaled (271629474215190517/500000000000000000:ℚ) (4095669393000,4101004515418), powerIntervalFromScaled (74706569920714613/125000000000000000:ℚ) (4709261967999,4714436494113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812), powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832)⟩,⟨powerIntervalFromScaled (296698753047940517/500000000000000000:ℚ) (4660292526564,4665484364354), powerIntervalFromScaled (81332177417439613/125000000000000000:ℚ) (5332630030864,5337521791732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4937051943065,4953136399448), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5292109456551,5307651727810)⟩,⟨powerIntervalFromScaled (242300230599040517/500000000000000000:ℚ) (3465199042155,3470558823765), powerIntervalFromScaled (67952110969789613/125000000000000000:ℚ) (4099617846050,4104952343435)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204)⟩,⟨powerIntervalFromScaled (266136389538621109/500000000000000000:ℚ) (3975067982548,3980419496367), powerIntervalFromScaled (58532231517436269/100000000000000000:ℚ) (4567805673176,4573028154171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344)⟩,⟨powerIntervalFromScaled (289593935231621109/500000000000000000:ℚ) (4497939936266,4503183758322), powerIntervalFromScaled (63550547352626269/100000000000000000:ℚ) (5151940291164,5156925532833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5292109456551,5307651727810), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5660496479474,5675360377858)⟩,⟨powerIntervalFromScaled (234364396155921109/500000000000000000:ℚ) (3300430067326,3305769844827), powerIntervalFromScaled (52658043980086269/100000000000000000:ℚ) (3913030254117,3918388131547)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925)⟩,⟨powerIntervalFromScaled (103574881535767291/200000000000000000:ℚ) (3818747594491,3824112389231), powerIntervalFromScaled (569611573038430903/1000000000000000000:ℚ) (4389558523127,4394832311158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (112235323816807291/200000000000000000:ℚ) (4294790274195,4300087070175), powerIntervalFromScaled (616584135932330903/1000000000000000000:ℚ) (4929088106129,4934175881739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5660496479474,5675360377858), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6042283479080,6056327984011)⟩,⟨powerIntervalFromScaled (89848147154047291/200000000000000000:ℚ) (3101628924984,3106928532392), powerIntervalFromScaled (505957746616830903/1000000000000000000:ℚ) (3690881535132,3696250270903)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (296117204935912769/500000000000000000:ℚ) (4646935208192,4652131638180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (317801864401062769/500000000000000000:ℚ) (5153105640891,5158090308913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6042283479080,6056327984011), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (261730826046112769/500000000000000000:ℚ) (3879171484798,3884532231792)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14003017742942,14024861822248)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343495227781/1250000000000:ℚ) (1511100759171,1515270881298)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539), powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259109768905230903/1000000000000000000:ℚ) (1386591402901,1390592292214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497)⟩,⟨powerIntervalFromScaled (28292401877482913/1000000000000000000:ℚ) (54306309427,54720947121), powerIntervalFromScaled (375054209313930903/1000000000000000000:ℚ) (2381855226151,2386843906600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14003017742942,14024861822248), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16548846328779,16587484753569)⟩,⟨powerIntervalFromScaled (137062477912982913/1000000000000000000:ℚ) (546190129005,548510828051), powerIntervalFromScaled (475375869921130903/1000000000000000000:ℚ) (3369126265257,3374475807782)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520)⟩,⟨powerIntervalFromScaled (123254352324009201/1000000000000000000:ℚ) (467603104746,469696292427), powerIntervalFromScaled (59558209077911719/200000000000000000:ℚ) (1699621459115,1704019653554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16970050813208,17011652025323)⟩,⟨powerIntervalFromScaled (238449015621609201/1000000000000000000:ℚ) (1227870952627,1231632196423), powerIntervalFromScaled (87849782893971719/200000000000000000:ℚ) (3001227951090,3006500278709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16548846328779,16587484753569), powerIntervalFromScaled (263954041/201548800:ℚ) (17907703399578,17956073467485)⟩,⟨powerIntervalFromScaled (338089928417909201/1000000000000000000:ℚ) (2046405059250,2051145159033), powerIntervalFromScaled (106738211737211719/200000000000000000:ℚ) (3990573032035,3995922734014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (176498026396588151/1000000000000000000:ℚ) (790693746703,793625040004), powerIntervalFromScaled (45830886161846823/125000000000000000:ℚ) (2304153014660,2309090633747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16970050813208,17011652025323), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (316987375761988151/1000000000000000000:ℚ) (1862270985338,1866841251204), powerIntervalFromScaled (66929011388671823/125000000000000000:ℚ) (4009632605160,4014979959612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (17907703399578,17956073467485), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247)⟩,⟨powerIntervalFromScaled (410752634398988151/1000000000000000000:ℚ) (2720710764231,2725880353578), powerIntervalFromScaled (77886958465371823/125000000000000000:ℚ) (5005427571834,5010481844913)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443)⟩,⟨powerIntervalFromScaled (262539269523747921/1000000000000000000:ℚ) (1413522520248,1417561349932), powerIntervalFromScaled (73313091752655673/200000000000000000:ℚ) (2303402556219,2308339663709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19221500660169,19279737694553)⟩,⟨powerIntervalFromScaled (430106894862947921/1000000000000000000:ℚ) (2910287213255,2915530606405), powerIntervalFromScaled (109939803734855673/200000000000000000:ℚ) (4166893915213,4172216915157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20054368220286,20119079209677)⟩,⟨powerIntervalFromScaled (517109970073047921/1000000000000000000:ℚ) (3810503870926,3815869110313), powerIntervalFromScaled (126726634037335673/200000000000000000:ℚ) (5129749916736,5134746008281)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011)⟩,⟨powerIntervalFromScaled (143626180747078563/500000000000000000:ℚ) (1612351486634,1616648116618), powerIntervalFromScaled (15821493048611971/40000000000000000:ℚ) (2574543253764,2579642842220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19221500660169,19279737694553), powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242)⟩,⟨powerIntervalFromScaled (234516231588228563/500000000000000000:ℚ) (3303558670479,3308898937706), powerIntervalFromScaled (23739144801535971/40000000000000000:ℚ) (4661224513972,4666416029265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20054368220286,20119079209677), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20798987008942,20869622873416)⟩,⟨powerIntervalFromScaled (276159609594078563/500000000000000000:ℚ) (4195983254825,4201300791459), powerIntervalFromScaled (26938201510231971/40000000000000000:ℚ) (5608178776013,5612910895938)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332)⟩,⟨powerIntervalFromScaled (77669616373645279/250000000000000000:ℚ) (1808298065994,1812813625066), powerIntervalFromScaled (423251004312259183/1000000000000000000:ℚ) (2842671659494,2847890859363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20806420709303,20877116357875)⟩,⟨powerIntervalFromScaled (126780565688495279/250000000000000000:ℚ) (3703315966377,3708684598921), powerIntervalFromScaled (636461050466559183/1000000000000000000:ℚ) (5163277381694,5168257026339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20798987008942,20869622873416), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21558203815588,21635008799348)⟩,⟨powerIntervalFromScaled (146616944980945279/250000000000000000:ℚ) (4580889181715,4586107492335), powerIntervalFromScaled (712250294613859183/1000000000000000000:ℚ) (6087051929401,6091460194796)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122)⟩,⟨powerIntervalFromScaled (177271746633399331/500000000000000000:ℚ) (2193730057661,2198588501700), powerIntervalFromScaled (104042911780507789/250000000000000000:ℚ) (2773382385582,2778574358456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20806420709303,20877116357875), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21213202150433,21287188037604)⟩,⟨powerIntervalFromScaled (283051954970499331/500000000000000000:ℚ) (4350069803925,4355353545338), powerIntervalFromScaled (159297379517557789/250000000000000000:ℚ) (5171925312872,5176900663709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21558203815588,21635008799348), powerIntervalFromScaled (295794799127/205579776000:ℚ) (21943298628296,22023280739669)⟩,⟨powerIntervalFromScaled (320641110284749331/500000000000000000:ℚ) (5220596465091,5225547257970), powerIntervalFromScaled (177699697069182789/250000000000000000:ℚ) (6068912582778,6073334144317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908)⟩,⟨powerIntervalFromScaled (36574845233594209/100000000000000000:ℚ) (2295895789893,2300827760268), powerIntervalFromScaled (428587987267583147/1000000000000000000:ℚ) (2895263795648,2900502013249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21213202150433,21287188037604), powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719)⟩,⟨powerIntervalFromScaled (58503754933174209/100000000000000000:ℚ) (4564554913621,4569778422331), powerIntervalFromScaled (657529613648683147/1000000000000000000:ℚ) (5415229326036,5420075362987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (21943298628296,22023280739669), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22332057461417,22415278928583)⟩,⟨powerIntervalFromScaled (65804719711804209/100000000000000000:ℚ) (5421466593686,5426309102996), powerIntervalFromScaled (728901136035083147/1000000000000000000:ℚ) (6296356180711,6300605386436)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999)⟩,⟨powerIntervalFromScaled (75324596196347669/200000000000000000:ℚ) (2396444523243,2401442374758), powerIntervalFromScaled (8813533630655139/20000000000000000:ℚ) (3015510490702,3020786994178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22039469376086,22120249864648)⟩,⟨powerIntervalFromScaled (120750922898907669/200000000000000000:ℚ) (4779769721285,4784918019579), powerIntervalFromScaled (13553164303953139/20000000000000000:ℚ) (5659459079273,5664159282050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22332057461417,22415278928583), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22724485084420,22811008519924)⟩,⟨powerIntervalFromScaled (134907744814587669/200000000000000000:ℚ) (5621386009549,5626109974306), powerIntervalFromScaled (14934681614505139/20000000000000000:ℚ) (6522987042751,6527052597438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317)⟩,⟨powerIntervalFromScaled (193582471812584777/500000000000000000:ℚ) (2495210274688,2500266842499), powerIntervalFromScaled (226217692339779763/500000000000000000:ℚ) (3133949611803,3139256984778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22039469376086,22120249864648), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231)⟩,⟨powerIntervalFromScaled (311126587196584777/500000000000000000:ℚ) (4995529507569,5000588220851), powerIntervalFromScaled (348786598385479763/500000000000000000:ℚ) (5904425519009,5908964013621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22724485084420,22811008519924), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23120586234442,23210474633006)⟩,⟨powerIntervalFromScaled (345377372613284777/500000000000000000:ℚ) (5820184916270,5824780722833), powerIntervalFromScaled (382147681274229763/500000000000000000:ℚ) (6748628086398,6752499391216)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803)⟩,⟨powerIntervalFromScaled (397372253413685147/1000000000000000000:ℚ) (2592034897522,2597143487508), powerIntervalFromScaled (231930902805723427/500000000000000000:ℚ) (3250415636274,3255746994813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22882715645328,22970579447486)⟩,⟨powerIntervalFromScaled (640531344921285147/1000000000000000000:ℚ) (5211656115016,5216611468689), powerIntervalFromScaled (358636242339873427/500000000000000000:ℚ) (6149945787660,6154307343281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23120586234442,23210474633006), powerIntervalFromScaled (814542909/548212736:ℚ) (23520365616764,23613682353122)⟩,⟨powerIntervalFromScaled (706693252525485147/1000000000000000000:ℚ) (6017698933918,6022157607862), powerIntervalFromScaled (390791387621673427/500000000000000000:ℚ) (6973107479050,6976774623814)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819)⟩,⟨powerIntervalFromScaled (407242870030482113/1000000000000000000:ℚ) (2686767615428,2691921993672), powerIntervalFromScaled (474953704896970927/1000000000000000000:ℚ) (3364749971826,3370098953643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22882715645328,22970579447486), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345)⟩,⟨powerIntervalFromScaled (658587286744282113/1000000000000000000:ℚ) (5427977499308,5432816315056), powerIntervalFromScaled (736754055049570927/1000000000000000000:ℚ) (6395842823051,6400012848366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23520365616764,23613682353122), powerIntervalFromScaled (76967072203/51394944000:ℚ) (23923827905277,24020636732046)⟩,⟨powerIntervalFromScaled (722352283887882113/1000000000000000000:ℚ) (6213768827311,6218082024949), powerIntervalFromScaled (798594163619670927/1000000000000000000:ℚ) (7196258385544,7199712140618)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543)⟩,⟨powerIntervalFromScaled (10419369941188347/25000000000000000:ℚ) (2779264614765,2784458996266), powerIntervalFromScaled (485708892459737637/1000000000000000000:ℚ) (3476800598428,3482161351437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384)⟩,⟨powerIntervalFromScaled (16910480082135847/25000000000000000:ℚ) (5644327330500,5649037022069), powerIntervalFromScaled (756015931543837637/1000000000000000000:ℚ) (6641945000453,6645909539546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (23923827905277,24020636732046), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24330977742939,24431342788509)⟩,⟨powerIntervalFromScaled (18443248029155847/25000000000000000:ℚ) (6408240260463,6412400260052), powerIntervalFromScaled (815327421256337637/1000000000000000000:ℚ) (7417918739126,7421150547021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350)⟩,⟨powerIntervalFromScaled (212983041506312461/500000000000000000:ℚ) (2869388686517,2874617723230), powerIntervalFromScaled (124031306355308163/250000000000000000:ℚ) (3586421751287,3591788921577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527)⟩,⟨powerIntervalFromScaled (347012669421462461/500000000000000000:ℚ) (5860544637261,5865113205791), powerIntervalFromScaled (193764045809733163/250000000000000000:ℚ) (6888085811530,6891831539382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24330977742939,24431342788509), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24741819742215,24845805508680)⟩,⟨powerIntervalFromScaled (376412144121212461/500000000000000000:ℚ) (6600963574080,6604963266751), powerIntervalFromScaled (207945122088558163/250000000000000000:ℚ) (7637931033218,7640932999906)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192)⟩,⟨powerIntervalFromScaled (434814813656563117/1000000000000000000:ℚ) (2957008910849,2962267679139), powerIntervalFromScaled (4049604848656221/8000000000000000:ℚ) (3693473639418,3698842358704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735)⟩,⟨powerIntervalFromScaled (711403976827863117/1000000000000000000:ℚ) (6076473488292,6080889517275), powerIntervalFromScaled (6350983381090621/8000000000000000:ℚ) (7134103575410,7137617793042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24741819742215,24845805508680), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25156358485518,25264029846619)⟩,⟨powerIntervalFromScaled (767633549242863117/1000000000000000000:ℚ) (6791793583430,6795626463863), powerIntervalFromScaled (6783610797797821/8000000000000000:ℚ) (7856142131573,7858907017544)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21946341424242,22026348765787)⟩,⟨powerIntervalFromScaled (228433543089969049/500000000000000000:ℚ) (3178960871876,3184278250555), powerIntervalFromScaled (497870837014021829/1000000000000000000:ℚ) (3604897598024,3610265364558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24842343232191,24947219777183)⟩,⟨powerIntervalFromScaled (371050704040469049/500000000000000000:ℚ) (6463868916916,6467983500709), powerIntervalFromScaled (789957938153621829/1000000000000000000:ℚ) (7082692663654,7086256296590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25156358485518,25264029846619), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25365015560069,25474554161730)⟩,⟨powerIntervalFromScaled (397851938417169049/500000000000000000:ℚ) (7158187703929,7161678586404), powerIntervalFromScaled (842691376608321829/1000000000000000000:ℚ) (7784950245503,7787793462103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21946341424242,22026348765787), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960)⟩,⟨powerIntervalFromScaled (92230840147772221/200000000000000000:ℚ) (3222696411448,3228022621633), powerIntervalFromScaled (502528207523729757/1000000000000000000:ℚ) (3654338707555,3659707392340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24842343232191,24947219777183), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680)⟩,⟨powerIntervalFromScaled (150150876306752221/200000000000000000:ℚ) (6574428446456,6578450703184), powerIntervalFromScaled (799059531295729757/1000000000000000000:ℚ) (7202394150792,7205841894629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25365015560069,25474554161730), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25574598525629,25686020724738)⟩,⟨powerIntervalFromScaled (160604322864312221/200000000000000000:ℚ) (7254700258237,7258096449041), powerIntervalFromScaled (850433260401529757/1000000000000000000:ℚ) (7889805058239,7892532577975)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22305388974718,22388387209559)⟩,⟨powerIntervalFromScaled (465354795991735889/1000000000000000000:ℚ) (3265732289830,3271066345079), powerIntervalFromScaled (101419804788719511/200000000000000000:ℚ) (3703067698399,3708436333600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25289574747610,25398437312027)⟩,⟨powerIntervalFromScaled (759349720639035889/1000000000000000000:ℚ) (6684837219557,6688764571442), powerIntervalFromScaled (161620806838079511/200000000000000000:ℚ) (7321971771912,7325300852578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25574598525629,25686020724738), powerIntervalFromScaled (637468859057/411159552000:ℚ) (25785107946734,25898430146073)⟩,⟨powerIntervalFromScaled (810267241969335889/1000000000000000000:ℚ) (7350663799636,7353963982697), powerIntervalFromScaled (171620663518999511/200000000000000000:ℚ) (7994123780457,7996734180362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22305388974718,22388387209559), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850)⟩,⟨powerIntervalFromScaled (469468645720796977/1000000000000000000:ℚ) (3308054131114,3313395094459), powerIntervalFromScaled (15986970032257297/31250000000000000:ℚ) (3751069341648,3756437013644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25289574747610,25398437312027), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404)⟩,⟨powerIntervalFromScaled (767887223009996977/1000000000000000000:ℚ) (6795077352738,6798907293685), powerIntervalFromScaled (25534100852738547/31250000000000000:ℚ) (7441407035538,7444614754195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (25785107946734,25898430146073), powerIntervalFromScaled (106647259499/68526592000:ℚ) (25996544386120,26111783034237)⟩,⟨powerIntervalFromScaled (817440542922396977/1000000000000000000:ℚ) (7446061597772,7449264529947), powerIntervalFromScaled (1690822877091667/1953125000000000:ℚ) (8097888921048,8100380855327)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710)⟩,⟨powerIntervalFromScaled (114821782429001307/250000000000000000:ℚ) (3203626007581,3208948474029), powerIntervalFromScaled (267180348028567951/500000000000000000:ℚ) (3997900339969,4003249155129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959)⟩,⟨powerIntervalFromScaled (190539573042676307/250000000000000000:ℚ) (6721039776461,6724935428853), powerIntervalFromScaled (424481902591017951/500000000000000000:ℚ) (7869868879086,7872618553531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (25996544386120,26111783034237), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26422200561755,26541321635541)⟩,⟨powerIntervalFromScaled (202583226575426307/250000000000000000:ℚ) (7351535303446,7354834606202), powerIntervalFromScaled (447375589020117951/500000000000000000:ℚ) (8498498904708,8500515517829)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389)⟩,⟨powerIntervalFromScaled (9334945513763443/20000000000000000:ℚ) (3280038320216,3285374799594), powerIntervalFromScaled (27152606515756549/50000000000000000:ℚ) (4093388517212,4098723998159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036)⟩,⟨powerIntervalFromScaled (15572210009987443/20000000000000000:ℚ) (6934346840427,6938049998980), powerIntervalFromScaled (43343421308991549/50000000000000000:ℚ) (8113865562792,8116339084319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26422200561755,26541321635541), powerIntervalFromScaled (324771174371/205579776000:ℚ) (26851571518893,26974641358721)⟩,⟨powerIntervalFromScaled (16479682653797443/20000000000000000:ℚ) (7533423625092,7536535935744), powerIntervalFromScaled (45488694667416549/50000000000000000:ℚ) (8708055493252,8709812426272)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071)⟩,⟨powerIntervalFromScaled (473855860902401519/1000000000000000000:ℚ) (3353377812211,3358725298139), powerIntervalFromScaled (275696369589943731/500000000000000000:ℚ) (4185690200696,4191009704203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579)⟩,⟨powerIntervalFromScaled (794827160577201519/1000000000000000000:ℚ) (7146652289623,7150154363538), powerIntervalFromScaled (442270343765343731/500000000000000000:ℚ) (8356994881377,8359182598717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (26851571518893,26974641358721), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27284661695877,27411747003911)⟩,⟨powerIntervalFromScaled (837341622151501519/1000000000000000000:ℚ) (7712753925477,7715675609257), powerIntervalFromScaled (462252467081943731/500000000000000000:ℚ) (8915105174089,8916598318488)⟩⟩])

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23959902154621,24057024770609)⟩,⟨powerIntervalFromScaled (480611185585443977/1000000000000000000:ℚ) (3423546439896,3428902265772), powerIntervalFromScaled (17480645627950571/31250000000000000:ℚ) (4274697028194,4279998312936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380)⟩,⟨powerIntervalFromScaled (810806759084843977/1000000000000000000:ℚ) (7357825295776,7361118240559), powerIntervalFromScaled (14093420733929973/15625000000000000:ℚ) (8599119409430,8601012262811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27284661695877,27411747003911), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27721475503415,27852643341712)⟩,⟨powerIntervalFromScaled (850403748444943977/1000000000000000000:ℚ) (7889404510871,7892132476451), powerIntervalFromScaled (14670976831323723/15625000000000000:ℚ) (9119517856100,9120743699951)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23959902154621,24057024770609), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846)⟩,⟨powerIntervalFromScaled (243505790431596059/500000000000000000:ℚ) (3490451050130,3495812873810), powerIntervalFromScaled (885959475932217/1562500000000000:ℚ) (4360305329564,4365586541034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669)⟩,⟨powerIntervalFromScaled (413273906061696059/500000000000000000:ℚ) (7567738552942,7570814863705), powerIntervalFromScaled (5744884467368243/6250000000000000:ℚ) (8840105151424,8841694666135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27721475503415,27852643341712), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28162017324956,28297335113593)⟩,⟨powerIntervalFromScaled (431584457871296059/500000000000000000:ℚ) (8063257159381,8065788848301), powerIntervalFromScaled (5956780579820743/6250000000000000:ℚ) (9321166866074,9322122483807)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24715680717547,24819435167932)⟩,⟨powerIntervalFromScaled (24652770382425249/50000000000000000:ℚ) (3554003260296,3559369048495), powerIntervalFromScaled (287145578538113263/500000000000000000:ℚ) (4442416012554,4447675667712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684)⟩,⟨powerIntervalFromScaled (42102443206340249/50000000000000000:ℚ) (7776268130698,7779120835300), powerIntervalFromScaled (468073426275713263/500000000000000000:ℚ) (9079821404353,9081099684161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28162017324956,28297335113593), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28606291517055,28745827032276)⟩,⟨powerIntervalFromScaled (43781777876295249/50000000000000000:ℚ) (8234197020503,8236530396467), powerIntervalFromScaled (483465171755313263/500000000000000000:ℚ) (9519928852069,9520611894093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24715680717547,24819435167932), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640)⟩,⟨powerIntervalFromScaled (49874105558683411/100000000000000000:ℚ) (3614119352388,3619487364812), powerIntervalFromScaled (290605086799783191/500000000000000000:ℚ) (4520934460914,4526171432579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233)⟩,⟨powerIntervalFromScaled (85730848683163411/100000000000000000:ℚ) (7983293339404,7985915991466), powerIntervalFromScaled (476436686029433191/500000000000000000:ℚ) (9318140631306,9319100351745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28606291517055,28745827032276), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29054302409733,29198123782120)⟩,⟨powerIntervalFromScaled (88780213553763411/100000000000000000:ℚ) (8402112522483,8404246060531), powerIntervalFromScaled (490238591623783191/500000000000000000:ℚ) (9715683694061,9716092376257)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25484078592866,25594686268662)⟩,⟨powerIntervalFromScaled (63008367757315439/125000000000000000:ℚ) (3670720179932,3676088953157), powerIntervalFromScaled (29388469039738587/50000000000000000:ℚ) (4595770443695,4600983944694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238)⟩,⟨powerIntervalFromScaled (109040659787777939/125000000000000000:ℚ) (8188696606332,8191083278127), powerIntervalFromScaled (48467976707618587/50000000000000000:ℚ) (9554938344865,9555572746392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29054302409733,29198123782120), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29506054306828,29654230019497)⟩,⟨powerIntervalFromScaled (112458392348840439/125000000000000000:ℚ) (8566895286840,8568827962404), powerIntervalFromScaled (49686187793913587/50000000000000000:ℚ) (9908314421247,9908447514333)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25484078592866,25594686268662), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916)⟩,⟨powerIntervalFromScaled (101806302246171129/200000000000000000:ℚ) (3723731086630,3729099417746), powerIntervalFromScaled (593967074796856849/1000000000000000000:ℚ) (4666838034830,4672027601913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274)⟩,⟨powerIntervalFromScaled (177419572401251129/200000000000000000:ℚ) (8392363361575,8394508636806), powerIntervalFromScaled (985603827732656849/1000000000000000000:ℚ) (9790092999402,9790395880446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29506054306828,29654230019497), powerIntervalFromScaled (11389135331/6852659200:ℚ) (29961551486337,30114150373152)⟩,⟨powerIntervalFromScaled (182245816525411129/200000000000000000:ℚ) (8728440049418,8730171327266), powerIntervalFromScaled (1006668434320456849/1000000000000000000:ℚ) (10097563954209,10097707135432)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641)⟩,⟨powerIntervalFromScaled (239330016818642527/500000000000000000:ℚ) (3403232313330,3408585942400), powerIntervalFromScaled (639691365726057179/1000000000000000000:ℚ) (5201660596224,5206621022500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125)⟩,⟨powerIntervalFromScaled (433325843207942527/500000000000000000:ℚ) (8110897853115,8113374798334), powerIntervalFromScaled (1051781015774457179/1000000000000000000:ℚ) (10765375068568,10766534648931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (29961551486337,30114150373152), powerIntervalFromScaled (86625863951/51394944000:ℚ) (30883798677419,31045451808309)⟩,⟨powerIntervalFromScaled (443756654151292527/500000000000000000:ℚ) (8398113893832,8400252247892), powerIntervalFromScaled (1066065855892857179/1000000000000000000:ℚ) (10979630784423,10981129485019)⟩⟩])

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27460469975055,27589194514556)⟩,⟨powerIntervalFromScaled (485401651515806231/1000000000000000000:ℚ) (3473583587418,3478944076732), powerIntervalFromScaled (162727624671397973/250000000000000000:ℚ) (5335664747888,5340554861671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041)⟩,⟨powerIntervalFromScaled (893596475791606231/1000000000000000000:ℚ) (8482458567307,8484494749661), powerIntervalFromScaled (270983475583522973/250000000000000000:ℚ) (11249497474800,11251432004726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (30883798677419,31045451808309), powerIntervalFromScaled (10333319167/6046464000:ℚ) (31821077702843,31992064578548)⟩,⟨powerIntervalFromScaled (907741599203906231/1000000000000000000:ℚ) (8679612002399,8681404617057), powerIntervalFromScaled (272799376271197973/250000000000000000:ℚ) (11359791296034,11361906687512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27460469975055,27589194514556), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (245333498752637231/500000000000000000:ℚ) (3528845228935,3534209647575), powerIntervalFromScaled (330329472789133809/500000000000000000:ℚ) (5452974747512,5457799276988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (459768122665437231/500000000000000000:ℚ) (8845096603063,8846679732772), powerIntervalFromScaled (557549225638883809/500000000000000000:ℚ) (11725099488665,11727825022957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (31821077702843,31992064578548), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (463363885142037231/500000000000000000:ℚ) (8946481317084,8947933872033), powerIntervalFromScaled (557549225638883809/500000000000000000:ℚ) (11725099488665,11727825022957)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T11Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T11Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T11Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T11Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T11Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T11Pack4Fast.wy smallRowParametersB6T11Pack4Fast.wz smallRowParametersB6T11Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6286658273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3984026273129/8000000000000:ℚ)):ℝ)*|v|^p+(((116229/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6511587273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3860547273129/8000000000000:ℚ)):ℝ)*|v|^p+(((112917/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7059056273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4217672273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-13069/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB6T9Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB6T10Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB6T11Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
