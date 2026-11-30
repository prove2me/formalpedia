-- Prove2me | solution 1 for Hlawka310.small_row_band_0_packet_5_6_7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:39:22.06075+00:00
-- url     : https://prove2.me/submissions/04f52b90-ba5f-4a48-bcea-387d5f513b3a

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

def smallRowParametersB0T5Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(6771090273129/8000000000000:ℚ),(3758466273129/8000000000000:ℚ),(10787/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (227931016364082311/250000000000000000:ℚ) (8724705180447,8726525092380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (219255316506507311/250000000000000000:ℚ) (8238954191908,8241394519032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (227931016364082311/250000000000000000:ℚ) (8724705180447,8726525092380)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467), powerIntervalFromScaled (7463809213/25697472000:ℚ) (736339282958,745499349759)⟩,⟨powerIntervalFromScaled (197524267866835241/250000000000000000:ℚ) (7062473931795,7066230098626), powerIntervalFromScaled (884466720057969547/1000000000000000000:ℚ) (8342413890948,8344725656519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1484678305752,1498160269495)⟩,⟨powerIntervalFromScaled (178707744873435241/250000000000000000:ℚ) (6092231489995,6096848941719), powerIntervalFromScaled (823274132676469547/1000000000000000000:ℚ) (7504600035069,7507894348263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1123620432172,1135322019253)⟩,⟨powerIntervalFromScaled (187778701129485241/250000000000000000:ℚ) (6554187423969,6558422118587), powerIntervalFromScaled (857219359952369547/1000000000000000000:ℚ) (7965829463581,7968599584222)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (736339282958,745499349759), powerIntervalFromScaled (16410832111/51394944000:ℚ) (899256391408,909581107358)⟩,⟨powerIntervalFromScaled (16760218830686403/20000000000000000:ℚ) (7703745409291,7706818551189), powerIntervalFromScaled (110687531673070701/125000000000000000:ℚ) (8356808434897,8359102157649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1484678305752,1498160269495), powerIntervalFromScaled (437175413/1007744000:ℚ) (1716779906805,1731177370942)⟩,⟨powerIntervalFromScaled (15117026303518403/20000000000000000:ℚ) (6615290673575,6619470937488), powerIntervalFromScaled (101333293888145701/125000000000000000:ℚ) (7335566277141,7339041995204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1123620432172,1135322019253), powerIntervalFromScaled (497627963/1284873600:ℚ) (1351367972926,1364247536853)⟩,⟨powerIntervalFromScaled (15850885971696403/20000000000000000:ℚ) (7094789594727,7098513404803), powerIntervalFromScaled (105846517307895701/125000000000000000:ℚ) (7822934313694,7825871310222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (899256391408,909581107358), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833)⟩,⟨powerIntervalFromScaled (424263243918298771/500000000000000000:ℚ) (7846871643904,7849780961889), powerIntervalFromScaled (447700914332949861/500000000000000000:ℚ) (8495117586881,8497236026223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1716779906805,1731177370942), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1966674951232,1981891272991)⟩,⟨powerIntervalFromScaled (379709933610398771/500000000000000000:ℚ) (6661447347876,6665585923482), powerIntervalFromScaled (406824738563099861/500000000000000000:ℚ) (7375449073042,7378882520549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1351367972926,1364247536853), powerIntervalFromScaled (674132563/1606092000:ℚ) (1601315881959,1615277940939)⟩,⟨powerIntervalFromScaled (398040600212998771/500000000000000000:ℚ) (7141578430333,7145254993969), powerIntervalFromScaled (425095335257049861/500000000000000000:ℚ) (7869600481500,7872483415100)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1276864553479,1289380539872)⟩,⟨powerIntervalFromScaled (854986210191632831/1000000000000000000:ℚ) (7935214785420,7938020990398), powerIntervalFromScaled (901267759969781887/1000000000000000000:ℚ) (8577399977973,8579412503524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1966674951232,1981891272991), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2234490022858,2250416390706)⟩,⟨powerIntervalFromScaled (758882625108232831/1000000000000000000:ℚ) (6654491886783,6658636775845), powerIntervalFromScaled (812537922890681887/1000000000000000000:ℚ) (7360580035562,7364029280909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1601315881959,1615277940939), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1873661636139,1888591913719)⟩,⟨powerIntervalFromScaled (795065072806932831/1000000000000000000:ℚ) (7128126163843,7131816359399), powerIntervalFromScaled (849073829817981887/1000000000000000000:ℚ) (7854344712894,7857245366972)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1276864553479,1289380539872), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856)⟩,⟨powerIntervalFromScaled (857394805610282227/1000000000000000000:ℚ) (7968236292490,7971003568668), powerIntervalFromScaled (451551828334030749/500000000000000000:ℚ) (8603204925188,8605183985847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2234490022858,2250416390706), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2520344855457,2536860879923)⟩,⟨powerIntervalFromScaled (754247324103582227/1000000000000000000:ℚ) (6594577943992,6598776755765), powerIntervalFromScaled (403670554865080749/500000000000000000:ℚ) (7291191885221,7294714245065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1873661636139,1888591913719), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2168589544018,2184356092932)⟩,⟨powerIntervalFromScaled (789497802802682227/1000000000000000000:ℚ) (7054567838629,7058331887262), powerIntervalFromScaled (421711974201030749/500000000000000000:ℚ) (7777315258497,7780304693987)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258)⟩,⟨powerIntervalFromScaled (855759346980667579/1000000000000000000:ℚ) (7945809561791,7948603299489), powerIntervalFromScaled (90091817348419719/100000000000000000:ℚ) (8572489104465,8574507985220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2520344855457,2536860879923), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2824353075463,2841327319291)⟩,⟨powerIntervalFromScaled (745523707877367579/1000000000000000000:ℚ) (6482295428707,6486593049861), powerIntervalFromScaled (79807101368679719/100000000000000000:ℚ) (7167944769257,7171594502242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2168589544018,2184356092932), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2486272482784,2502726668407)⟩,⟨powerIntervalFromScaled (779383772965767579/1000000000000000000:ℚ) (6921566370458,6925460971115), powerIntervalFromScaled (83324654483069719/100000000000000000:ℚ) (7639177952972,7642323674845)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424)⟩,⟨powerIntervalFromScaled (212522356097590787/250000000000000000:ℚ) (7868217090838,7871101633192), powerIntervalFromScaled (223680804482362333/250000000000000000:ℚ) (8485615124524,8487745717266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2824353075463,2841327319291), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3146622828131,3163913284954)⟩,⟨powerIntervalFromScaled (183180933484340787/250000000000000000:ℚ) (6318676146364,6323112420345), powerIntervalFromScaled (196185615972587333/250000000000000000:ℚ) (6991932499499,6995758511498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2486272482784,2502726668407), powerIntervalFromScaled (882523/1606092:ℚ) (2826873307364,2843850676334)⟩,⟨powerIntervalFromScaled (191182498699840787/250000000000000000:ℚ) (6730321386875,6734396848765), powerIntervalFromScaled (204637630789562333/250000000000000000:ℚ) (7441124673929,7444487796956)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397)⟩,⟨powerIntervalFromScaled (405847544982435161/500000000000000000:ℚ) (7349312083240,7352773269850), powerIntervalFromScaled (897210599724269033/1000000000000000000:ℚ) (8520462229700,8522548174588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3146622828131,3163913284954), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3846355229066,3863811951120)⟩,⟨powerIntervalFromScaled (339975928546285161/500000000000000000:ℚ) (5658559169872,5663487278492), powerIntervalFromScaled (780049861489369033/1000000000000000000:ℚ) (6930300421556,6934186567953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2826873307364,2843850676334), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3577436686075,3594907573845)⟩,⟨powerIntervalFromScaled (353421147410035161/500000000000000000:ℚ) (5991993742127,5996687315942), powerIntervalFromScaled (812024813566069033/1000000000000000000:ℚ) (7353719541454,7357176060381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695)⟩,⟨powerIntervalFromScaled (776695602086933071/1000000000000000000:ℚ) (6886353997829,6890282511896), powerIntervalFromScaled (172137569691451027/200000000000000000:ℚ) (8013454967952,8016168597355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3846355229066,3863811951120), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4620316071327,4637254378480)⟩,⟨powerIntervalFromScaled (630430018508433071/1000000000000000000:ℚ) (5060878101553,5066150202341), powerIntervalFromScaled (145807399989451027/200000000000000000:ℚ) (6271800314262,6276275125904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3577436686075,3594907573845), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4421421618243,4438556286393)⟩,⟨powerIntervalFromScaled (650299827717133071/1000000000000000000:ℚ) (5298099786228,5303247597097), powerIntervalFromScaled (151185770849271027/200000000000000000:ℚ) (6616292485404,6620471849699)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (162086825340928823/250000000000000000:ℚ) (5274634002969,5279794843953), powerIntervalFromScaled (405979980903762769/500000000000000000:ℚ) (7352852592235,7356310029616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4620316071327,4637254378480), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (332829196433762769/500000000000000000:ℚ) (5483848117208,5488887238016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4421421618243,4438556286393), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (342773919087962769/500000000000000000:ℚ) (5727439511377,5732321573578)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8489964557589,8496553888090)⟩,⟨powerIntervalFromScaled (278034611191/1000000000000:ℚ) (1511416068728,1515788499822), powerIntervalFromScaled (362854330063614839/500000000000000000:ℚ) (6229578197638,6234087263001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220)⟩,⟨powerIntervalFromScaled (20863481489/500000000000:ℚ) (91933201509,92594643709), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (429021187/401523000:ℚ) (11492472056308,11500087362745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8489964557589,8496553888090), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135434134449464759/250000000000000000:ℚ) (4045950542852,4051551501418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (117419420557137333/250000000000000000:ℚ) (3277284725304,3282878914984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11492472056308,11500087362745), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (157809076999137333/250000000000000000:ℚ) (5070435827811,5075703244200)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16564524453756,16604380683347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67880511364157311/250000000000000000:ℚ) (1459447496895,1463747882796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19852397046237,19917329557571)⟩,⟨powerIntervalFromScaled (52971720434360337/500000000000000000:ℚ) (363767280263,365614888016), powerIntervalFromScaled (150704233219757311/250000000000000000:ℚ) (4737092273241,4742506423423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22066062321191,22149382616959)⟩,⟨powerIntervalFromScaled (133157855544110337/500000000000000000:ℚ) (1418326479163,1422567854929), powerIntervalFromScaled (206505559704457311/250000000000000000:ℚ) (7541608733178,7544862548635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16564524453756,16604380683347), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (224275922697365257/500000000000000000:ℚ) (3062027922436,3067573273373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19852397046237,19917329557571), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23483691248017,23579354724059)⟩,⟨powerIntervalFromScaled (241212502723533111/1000000000000000000:ℚ) (1225475091681,1229414426908), powerIntervalFromScaled (405968545749665257/500000000000000000:ℚ) (7352546865971,7356004627205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22066062321191,22149382616959), powerIntervalFromScaled (79676453/50190375:ℚ) (26393079037025,26515337159467)⟩,⟨powerIntervalFromScaled (462579030218933111/1000000000000000000:ℚ) (3204429161012,3210009314736), powerIntervalFromScaled (552767667520065257/500000000000000000:ℚ) (11593729480160,11596354907632)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21657357216661,21737198990501)⟩,⟨powerIntervalFromScaled (1311912401333721/10000000000000000:ℚ) (498723142985,501014457202), powerIntervalFromScaled (43146324079647577/100000000000000000:ℚ) (2891395601859,2896885865273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23483691248017,23579354724059), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25419402623608,25532579852730)⟩,⟨powerIntervalFromScaled (4915258921819721/10000000000000000:ℚ) (3504803981846,3510426302687), powerIntervalFromScaled (81100132701937577/100000000000000000:ℚ) (7340041247890,7343512239529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26393079037025,26515337159467), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28709105058882,28853646088086)⟩,⟨powerIntervalFromScaled (7824646710827721/10000000000000000:ℚ) (6961994257493,6965849584315), powerIntervalFromScaled (114310795055497577/100000000000000000:ℚ) (12179143443813,12182820303139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21657357216661,21737198990501), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861)⟩,⟨powerIntervalFromScaled (186110368758908391/1000000000000000000:ℚ) (835684350618,838861515856), powerIntervalFromScaled (252841724027513171/500000000000000000:ℚ) (3654842060020,3660470477897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25419402623608,25532579852730), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27435564314096,27567736342454)⟩,⟨powerIntervalFromScaled (562314909453608391/1000000000000000000:ℚ) (4274863626909,4280421310379), powerIntervalFromScaled (450721420007163171/500000000000000000:ℚ) (8579859784560,8581869125240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28709105058882,28853646088086), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31127359620862,31296125869182)⟩,⟨powerIntervalFromScaled (891285152981008391/1000000000000000000:ℚ) (8437525286867,8439717135696), powerIntervalFromScaled (637140896343563171/500000000000000000:ℚ) (14294018171624,14301839364990)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24472672290402,24577191785138)⟩,⟨powerIntervalFromScaled (306643792272309759/1000000000000000000:ℚ) (1746522808385,1751188269461), powerIntervalFromScaled (479230667558616861/1000000000000000000:ℚ) (3376159720741,3381769008001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27435564314096,27567736342454), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28473905958667,28616141847657)⟩,⟨powerIntervalFromScaled (698779361401509759/1000000000000000000:ℚ) (5891369921254,5896137333687), powerIntervalFromScaled (883125673810516861/1000000000000000000:ℚ) (8323748394799,8326083500128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31127359620862,31296125869182), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32374946424174,32556568638846)⟩,⟨powerIntervalFromScaled (1067958892078109759/1000000000000000000:ℚ) (11017612446511,11019247412648), powerIntervalFromScaled (1277168352929416861/1000000000000000000:ℚ) (14341768941761,14349689538973)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24472672290402,24577191785138), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25451212370683,25564683474399)⟩,⟨powerIntervalFromScaled (334819473756244583/1000000000000000000:ℚ) (1988520602449,1993437000054), powerIntervalFromScaled (512593614408153687/1000000000000000000:ℚ) (3728807381461,3734435314886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28473905958667,28616141847657), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29532469317405,29685152483255)⟩,⟨powerIntervalFromScaled (734942840582744583/1000000000000000000:ℚ) (6346945722535,6351358498435), powerIntervalFromScaled (924640515293753687/1000000000000000000:ℚ) (8907781329441,8909356568881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32374946424174,32556568638846), powerIntervalFromScaled (5724464303/3212184000:ℚ) (33648237261080,33843218824543)⟩,⟨powerIntervalFromScaled (1125046887133444583/1000000000000000000:ℚ) (11896579253233,11899743093019), powerIntervalFromScaled (1340447149422553687/1000000000000000000:ℚ) (15401308068388,15411495668669)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25451212370683,25564683474399), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26449866382615,26572659517614)⟩,⟨powerIntervalFromScaled (362475272670371231/1000000000000000000:ℚ) (2235686732926,2240812827923), powerIntervalFromScaled (54545353952725469/100000000000000000:ℚ) (4086996998140,4092591622193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29532469317405,29685152483255), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30611289571879,30774807686154)⟩,⟨powerIntervalFromScaled (770600967342571231/1000000000000000000:ℚ) (6806735256027,6810739435648), powerIntervalFromScaled (96566835638125469/100000000000000000:ℚ) (9497367398801,9498116218261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (33648237261080,33843218824543), powerIntervalFromScaled (11657319043/6424368000:ℚ) (34947279394215,35156129438152)⟩,⟨powerIntervalFromScaled (1182177761710071231/1000000000000000000:ℚ) (12797631571616,12802466133498), powerIntervalFromScaled (140380053158105469/100000000000000000:ℚ) (16486117450174,16498742038800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26449866382615,26572659517614), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (194803319130637231/500000000000000000:ℚ) (2487061436989,2492357856351), powerIntervalFromScaled (577805042770478729/1000000000000000000:ℚ) (4449834561849,4455346475943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30611289571879,30774807686154), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (402874478593837231/500000000000000000:ℚ) (7269975836947,7273520351325), powerIntervalFromScaled (1006203546521778729/1000000000000000000:ℚ) (10091570428087,10091711277965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (34947279394215,35156129438152), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (619673969710637231/500000000000000000:ℚ) (13720207060633,13726853120090), powerIntervalFromScaled (1467224181180678729/1000000000000000000:ℚ) (17595627460194,17610857871549)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T5Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T5Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (1017471559/3212184000:ℚ) (884144262009,894367304176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50279238005497577/100000000000000000:ℚ) (3624038677188,3629666624465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (461763727/1070728000:ℚ) (1695519472392,1709839616336)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2214489889589,2230368742604)⟩,⟨powerIntervalFromScaled (288315923839433111/1000000000000000000:ℚ) (1594642059959,1599124207925), powerIntervalFromScaled (281352261457265257/500000000000000000:ℚ) (4279236739403,4284793410484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (884144262009,894367304176), powerIntervalFromScaled (536919011/1284873600:ℚ) (1586397704233,1600300676944)⟩,⟨powerIntervalFromScaled (351322730405433111/1000000000000000000:ℚ) (2134891911852,2139937819823), powerIntervalFromScaled (310483596446265257/500000000000000000:ℚ) (4949142069408,4954466873857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1695519472392,1709839616336), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2644452037637,2661175032360)⟩,⟨powerIntervalFromScaled (245235294863833111/1000000000000000000:ℚ) (1255764499253,1259754176491), powerIntervalFromScaled (269914835927115257/500000000000000000:ℚ) (4024945157401,4030549111814)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2214489889589,2230368742604), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2649322185252,2666052729328)⟩,⟨powerIntervalFromScaled (220402827027110337/500000000000000000:ℚ) (2984290115250,2989812222759), powerIntervalFromScaled (285657737633575019/500000000000000000:ℚ) (4376255291900,4381787758681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1586397704233,1600300676944), powerIntervalFromScaled (6018842047/12848736000:ℚ) (2018723600089,2034090796598)⟩,⟨powerIntervalFromScaled (252000923663610337/500000000000000000:ℚ) (3636914921799,3642543114288), powerIntervalFromScaled (317062346901375019/500000000000000000:ℚ) (5104722350034,5109972735883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2644452037637,2661175032360), powerIntervalFromScaled (499341369/856582400:ℚ) (3202402570337,3219731390028)⟩,⟨powerIntervalFromScaled (192718893992110337/500000000000000000:ℚ) (2447877421693,2453149953313), powerIntervalFromScaled (264159630231175019/500000000000000000:ℚ) (3898902448898,3904520829197)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2649322185252,2666052729328), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779)⟩,⟨powerIntervalFromScaled (59571491375308131/125000000000000000:ℚ) (3348546219491,3354151741598), powerIntervalFromScaled (150382939649182311/250000000000000000:ℚ) (4722191450861,4727611341325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (2018723600089,2034090796598), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (67321261365308131/125000000000000000:ℚ) (4011089400479,4016695239371), powerIntervalFromScaled (166147904278257311/250000000000000000:ℚ) (5470879796255,5475926821420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3202402570337,3219731390028), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501)⟩,⟨powerIntervalFromScaled (50926026428783131/125000000000000000:ℚ) (2656621434826,2662010521629), powerIntervalFromScaled (136555930022057311/250000000000000000:ℚ) (4095518721895,4101111951626)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3378877323738,3396297537755)⟩,⟨powerIntervalFromScaled (131254313166935241/250000000000000000:ℚ) (3862983885733,3868605245196), powerIntervalFromScaled (587188500597669039/1000000000000000000:ℚ) (4556922151892,4562400839058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2770680918606,2787586058687)⟩,⟨powerIntervalFromScaled (146472100143635241/250000000000000000:ℚ) (4542035942038,4547519480312), powerIntervalFromScaled (649108251711469039/1000000000000000000:ℚ) (5283775233511,5288931017466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4145280881169,4162617481881)⟩,⟨powerIntervalFromScaled (112096314563785241/250000000000000000:ℚ) (3060349342753,3065894223959), powerIntervalFromScaled (518043599264669039/1000000000000000000:ℚ) (3787479320220,3793105271788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3378877323738,3396297537755), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020)⟩,⟨powerIntervalFromScaled (265977054404968441/500000000000000000:ℚ) (3938565361747,3944179864812), powerIntervalFromScaled (592717331795069547/1000000000000000000:ℚ) (4620402710398,4625859879286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2770680918606,2787586058687), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3049234259218,3066446443453)⟩,⟨powerIntervalFromScaled (295671243533318441/500000000000000000:ℚ) (4604590658146,4610053312289), powerIntervalFromScaled (653536972308269547/1000000000000000000:ℚ) (5337078273094,5342204089293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4145280881169,4162617481881), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4488084886506,4505158368059)⟩,⟨powerIntervalFromScaled (223735647303018441/500000000000000000:ℚ) (3051145268729,3056687549236), powerIntervalFromScaled (516076976051969547/1000000000000000000:ℚ) (3766273526400,3771900355752)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3917296486794,3934734355190)⟩,⟨powerIntervalFromScaled (10709912335022403/20000000000000000:ℚ) (3977334092196,3982944215297), powerIntervalFromScaled (74356094826945701/125000000000000000:ℚ) (4644950730943,4650399220285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3049234259218,3066446443453), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3341857421595,3359262164257)⟩,⟨powerIntervalFromScaled (11860856716888403/20000000000000000:ℚ) (4624148882930,4629604740130), powerIntervalFromScaled (81776344469820701/125000000000000000:ℚ) (5345202886846,5350324063624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4488084886506,4505158368059), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4845245183388,4861912661668)⟩,⟨powerIntervalFromScaled (8855555722066403/20000000000000000:ℚ) (3004020442419,3009548739349), powerIntervalFromScaled (63790711628720701/125000000000000000:ℚ) (3704479232982,3710107575501)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (25/64:ℚ) (1375984916460,1388980257437)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3917296486794,3934734355190), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4058454577259,4075836931088)⟩,⟨powerIntervalFromScaled (275012650705548771/500000000000000000:ℚ) (4137665389310,4143251325587), powerIntervalFromScaled (29039595413816113/50000000000000000:ℚ) (4483832636301,4489334423821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3341857421595,3359262164257), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3493466346948,3510922353335)⟩,⟨powerIntervalFromScaled (303258379593198771/500000000000000000:ℚ) (4780073978417,4785471170129), powerIntervalFromScaled (31916790739811113/50000000000000000:ℚ) (5154843719553,5160068576943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4845245183388,4861912661668), powerIntervalFromScaled (37106653447/51394944000:ℚ) (5029226960961,5045636052665)⟩,⟨powerIntervalFromScaled (226522694626698771/500000000000000000:ℚ) (3107417979979,3112975501821), powerIntervalFromScaled (24399851930846113/50000000000000000:ℚ) (3467723153570,3473342470063)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1375984916460,1388980257437), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4058454577259,4075836931088), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610)⟩,⟨powerIntervalFromScaled (549101515788086947/1000000000000000000:ℚ) (4127410935297,4132998706766), powerIntervalFromScaled (289741005040399861/500000000000000000:ℚ) (4468912409926,4474418690233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3493466346948,3510922353335), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3648617800465,3666093977482)⟩,⟨powerIntervalFromScaled (604446687600886947/1000000000000000000:ℚ) (4756010062568,4761416821833), powerIntervalFromScaled (317990416555949861/500000000000000000:ℚ) (5126794916764,5132034152557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (5029226960961,5045636052665), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5216819206382,5232932047015)⟩,⟨powerIntervalFromScaled (447762880647586947/1000000000000000000:ℚ) (3054080715450,3059623830001), powerIntervalFromScaled (241202385855299861/500000000000000000:ℚ) (3409221445152,3414834786429)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4348668943009,4365864952862)⟩,⟨powerIntervalFromScaled (547337768892632831/1000000000000000000:ℚ) (4107855329347,4113446492562), powerIntervalFromScaled (577330139783376111/1000000000000000000:ℚ) (4444436661923,4449950147379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3648617800465,3666093977482), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3807319816892,3824784276160)⟩,⟨powerIntervalFromScaled (601445836562832831/1000000000000000000:ℚ) (4721195776770,4726616048241), powerIntervalFromScaled (632692739995676111/1000000000000000000:ℚ) (5087715056358,5092973934072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5216819206382,5232932047015), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5408028819586,5423806851066)⟩,⟨powerIntervalFromScaled (441543579072232831/1000000000000000000:ℚ) (2991667824463,2997192269647), powerIntervalFromScaled (475872599403976111/1000000000000000000:ℚ) (3341295158017,3346899633826)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4348668943009,4365864952862), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011)⟩,⟨powerIntervalFromScaled (544735995614062981/1000000000000000000:ℚ) (4079062830754,4084658728578), powerIntervalFromScaled (574338523712981887/1000000000000000000:ℚ) (4410481632351,4416004772075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3807319816892,3824784276160), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3969580286493,3987000357204)⟩,⟨powerIntervalFromScaled (597515854294762981/1000000000000000000:ℚ) (4675727183755,4681164511355), powerIntervalFromScaled (628473436324681887/1000000000000000000:ℚ) (5037709049046,5042992390794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5408028819586,5423806851066), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5602862595629,5618266575777)⟩,⟨powerIntervalFromScaled (434389232437462981/1000000000000000000:ℚ) (2920387659460,2925888344503), powerIntervalFromScaled (468402536055281887/1000000000000000000:ℚ) (3264158626696,3269750472093)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359)⟩,⟨powerIntervalFromScaled (525880633159982227/1000000000000000000:ℚ) (3872365204977,3877985835400), powerIntervalFromScaled (290508320527030749/500000000000000000:ℚ) (4486394037816,4491895046407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3969580286493,3987000357204), powerIntervalFromScaled (574496653/856582400:ℚ) (4304807456019,4322037669009)⟩,⟨powerIntervalFromScaled (575729645194982227/1000000000000000000:ℚ) (4426260498967,4431779201869), powerIntervalFromScaled (316916041683330749/500000000000000000:ℚ) (5101245532098,5106497660998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5602862595629,5618266575777), powerIntervalFromScaled (10088728283/12848736000:ℚ) (6003429311894,6017964772213)⟩,⟨powerIntervalFromScaled (406136934874582227/1000000000000000000:ℚ) (2644393323745,2649776294595), powerIntervalFromScaled (235251926226530749/500000000000000000:ℚ) (3285798222197,3291393889365)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732)⟩,⟨powerIntervalFromScaled (515979942533267579/1000000000000000000:ℚ) (3765228223610,3770855091518), powerIntervalFromScaled (56972483597409719/100000000000000000:ℚ) (4358280964911,4363818166251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4304807456019,4322037669009), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4654359739653,4671260324375)⟩,⟨powerIntervalFromScaled (562530407368967579/1000000000000000000:ℚ) (4277282247588,4282839371985), powerIntervalFromScaled (61962475363059719/100000000000000000:ℚ) (4933355977601,4938687919239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (6003429311894,6017964772213), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6418571740708,6432073728368)⟩,⟨powerIntervalFromScaled (386449066969667579/1000000000000000000:ℚ) (2457364223998,2462642626508), powerIntervalFromScaled (44976256804309719/100000000000000000:ℚ) (3074236426393,3079785151449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928)⟩,⟨powerIntervalFromScaled (125690207059990787/250000000000000000:ℚ) (3623702967099,3629330907048), powerIntervalFromScaled (138782043991162333/250000000000000000:ℚ) (4194457330724,4200032402520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4654359739653,4671260324375), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434)⟩,⟨powerIntervalFromScaled (136410742647340787/250000000000000000:ℚ) (4089092442122,4094686725835), powerIntervalFromScaled (150435449367837333/250000000000000000:ℚ) (4724625689844,4730044647464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6418571740708,6432073728368), powerIntervalFromScaled (536919011/642436800:ℚ) (6848340786942,6860639190504)⟩,⟨powerIntervalFromScaled (90762785845590787/250000000000000000:ℚ) (2240931958346,2246062033070), powerIntervalFromScaled (106330149341462333/250000000000000000:ℚ) (2830835988167,2836303042932)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846)⟩,⟨powerIntervalFromScaled (189333423459985161/500000000000000000:ℚ) (2384665223890,2389897190160), powerIntervalFromScaled (113777743020831027/200000000000000000:ℚ) (4348842318515,4354381960719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6618980467603,6631937592444)⟩,⟨powerIntervalFromScaled (201569646480085161/500000000000000000:ℚ) (2615631868881,2621000112864), powerIntervalFromScaled (122368593115271027/200000000000000000:ℚ) (4842169162772,4847540813151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6848340786942,6860639190504), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8714654043659,8720338144725)⟩,⟨powerIntervalFromScaled (97149618866035161/500000000000000000:ℚ) (890528472527,893827283580), powerIntervalFromScaled (85767688831931027/200000000000000000:ℚ) (2865467447969,2870948014647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (220624441074462769/500000000000000000:ℚ) (2988720765872,2994244280602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6618980467603,6631937592444), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (232895976619962769/500000000000000000:ℚ) (3237338881941,3242925686122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8714654043659,8720338144725), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (7876163295028823/250000000000000000:ℚ) (60717661661,61193310139), powerIntervalFromScaled (128112297817162769/500000000000000000:ℚ) (1339712721669,1343836156593)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15716888944907,15750765417907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4473865417907/10000000000000:ℚ) (3050292218407,3055834255728)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826), powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59935418356662333/250000000000000000:ℚ) (1214460264321,1218381009742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15362812194740,15394255038682)⟩,⟨powerIntervalFromScaled (10930410485232831/1000000000000000000:ℚ) (12724884219,12855243210), powerIntervalFromScaled (87805818826212333/250000000000000000:ℚ) (2133999819475,2139044985734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15716888944907,15750765417907), powerIntervalFromScaled (574496653/428291200:ℚ) (18528981110897,18583479037012)⟩,⟨powerIntervalFromScaled (300233158669532831/1000000000000000000:ℚ) (1692892744385,1697495880500), powerIntervalFromScaled (167536418784462333/250000000000000000:ℚ) (5538506335835,5543511628134)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15375028054603,15406554213665)⟩,⟨powerIntervalFromScaled (1982483231840403/20000000000000000:ℚ) (329738591101,331463129954), powerIntervalFromScaled (135301444586599861/500000000000000000:ℚ) (1452160228770,1456450287952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15362812194740,15394255038682), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16722571265151,16763565793804)⟩,⟨powerIntervalFromScaled (4197405434882403/20000000000000000:ℚ) (997861835685,1001384009826), powerIntervalFromScaled (203152023593549861/500000000000000000:ℚ) (2645999698814,2651383478027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18528981110897,18583479037012), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20026131409048,20092465815538)⟩,⟨powerIntervalFromScaled (10529743267196403/20000000000000000:ℚ) (3878960028555,3884580125681), powerIntervalFromScaled (369597024680249861/500000000000000000:ℚ) (6401216140693,6405583267923)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15375028054603,15406554213665), powerIntervalFromScaled (12838749773/10278988800:ℚ) (15951514300693,15987024517169)⟩,⟨powerIntervalFromScaled (90054968436118441/500000000000000000:ℚ) (796217657318,799303890956), powerIntervalFromScaled (273927515885769547/1000000000000000000:ℚ) (1478574172824,1482901398680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16722571265151,16763565793804), powerIntervalFromScaled (6695239603/5139494400:ℚ) (17425129958050,17471270310681)⟩,⟨powerIntervalFromScaled (157432128963518441/500000000000000000:ℚ) (1816077968729,1820820518032), powerIntervalFromScaled (422352095236969547/1000000000000000000:ℚ) (2801718435186,2807173628243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20026131409048,20092465815538), powerIntervalFromScaled (12139584997/8565824000:ℚ) (20797582522205,20870228457756)⟩,⟨powerIntervalFromScaled (322610136158368441/500000000000000000:ℚ) (5237122928306,5242304266901), powerIntervalFromScaled (762247909944469547/1000000000000000000:ℚ) (6698099515093,6702204638645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (15951514300693,15987024517169), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919)⟩,⟨powerIntervalFromScaled (51104609128135241/250000000000000000:ℚ) (959834337299,963279502929), powerIntervalFromScaled (302220891138269039/1000000000000000000:ℚ) (1709463960754,1714086628577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6695239603/5139494400:ℚ) (17425129958050,17471270310681), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (87945000562060241/250000000000000000:ℚ) (2138995096273,2144044408416), powerIntervalFromScaled (463779516906269039/1000000000000000000:ℚ) (3216712957995,3222295654220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (20797582522205,20870228457756), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063)⟩,⟨powerIntervalFromScaled (172256314665935241/250000000000000000:ℚ) (5770377933821,5775230650392), powerIntervalFromScaled (810695492852669039/1000000000000000000:ℚ) (7335955549177,7339430856259)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17137879749794,17181899427464)⟩,⟨powerIntervalFromScaled (56866478232932519/250000000000000000:ℚ) (1123792172044,1127553951180), powerIntervalFromScaled (82318479967082311/250000000000000000:ℚ) (1940093813627,1944963790370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (11591833963/8565824000:ℚ) (18875754080366,18932943576588)⟩,⟨powerIntervalFromScaled (96959545787807519/250000000000000000:ℚ) (2470414795675,2475701183001), powerIntervalFromScaled (126094583695182311/250000000000000000:ℚ) (3640926092509,3646554347138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063), powerIntervalFromScaled (443741869/302323200:ℚ) (22386374157411,22472446099742)⟩,⟨powerIntervalFromScaled (182996376927682519/250000000000000000:ℚ) (6309280784837,6313724825645), powerIntervalFromScaled (214582146774032311/250000000000000000:ℚ) (7981050200269,7983802313904)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17137879749794,17181899427464), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850)⟩,⟨powerIntervalFromScaled (31154980419970631/125000000000000000:ℚ) (1286152467253,1290191525992), powerIntervalFromScaled (355071797514388703/1000000000000000000:ℚ) (2168607851085,2173681375511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (18875754080366,18932943576588), powerIntervalFromScaled (1041916289/755808000:ℚ) (19623877346884,19686977013585)⟩,⟨powerIntervalFromScaled (52878409552120631/125000000000000000:ℚ) (2808332642261,2813790570223), powerIntervalFromScaled (544134839487888703/1000000000000000000:ℚ) (4072419439247,4078016385474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22386374157411,22472446099742), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23203768366303,23296961195322)⟩,⟨powerIntervalFromScaled (96761160515183131/125000000000000000:ℚ) (6852269180820,6856230260411), powerIntervalFromScaled (905133257661588703/1000000000000000000:ℚ) (8631761621611,8633703511060)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18056947480575,18107831758061)⟩,⟨powerIntervalFromScaled (145140513709096701/500000000000000000:ℚ) (1610712427215,1615214983776), powerIntervalFromScaled (174083820016075019/500000000000000000:ℚ) (2106650086614,2111672235402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19623877346884,19686977013585), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20003654193755,20069806818564)⟩,⟨powerIntervalFromScaled (238944529962096701/500000000000000000:ℚ) (3362216709241,3367824138686), powerIntervalFromScaled (272182573041225019/500000000000000000:ℚ) (4074964150448,4080560697046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23203768366303,23296961195322), powerIntervalFromScaled (77385073541/51394944000:ℚ) (23618226607540,23715083230745)⟩,⟨powerIntervalFromScaled (417939080933046701/500000000000000000:ℚ) (7674820150041,7677925909285), powerIntervalFromScaled (454446393650275019/500000000000000000:ℚ) (8684739162783,8686611711634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18056947480575,18107831758061), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821)⟩,⟨powerIntervalFromScaled (15032173383889309/50000000000000000:ℚ) (1696309119088,1700916302159), powerIntervalFromScaled (22479206661287421/62500000000000000:ℚ) (2210167714561,2215274177978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20003654193755,20069806818564), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20387245833230,20456517217621)⟩,⟨powerIntervalFromScaled (24765706949789309/50000000000000000:ℚ) (3544751807317,3550376693783), powerIntervalFromScaled (35193930447537421/62500000000000000:ℚ) (4283709563802,4289265192345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (23618226607540,23715083230745), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24036529935253,24137119771721)⟩,⟨powerIntervalFromScaled (42838569018714309/50000000000000000:ℚ) (7959684976963,7962462354306), powerIntervalFromScaled (58197696410662421/62500000000000000:ℚ) (9000697117547,9002145974320)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18683643542163,18739338108360)⟩,⟨powerIntervalFromScaled (155340999800187049/500000000000000000:ℚ) (1780581470574,1785285198464), powerIntervalFromScaled (185422292347393767/500000000000000000:ℚ) (2312305685645,2317488065287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20387245833230,20456517217621), powerIntervalFromScaled (72799263463/51394944000:ℚ) (20774655717397,20847112073727)⟩,⟨powerIntervalFromScaled (256258513473637049/500000000000000000:ℚ) (3727984984725,3733612935951), powerIntervalFromScaled (290810990615743767/500000000000000000:ℚ) (4493295775385,4498794674017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24036529935253,24137119771721), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24458681565318,24563074419730)⟩,⟨powerIntervalFromScaled (438722718574787049/500000000000000000:ℚ) (8244837146097,8247270215878), powerIntervalFromScaled (476609107915893767/500000000000000000:ℚ) (9317167866673,9318175365915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18683643542163,18739338108360), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519)⟩,⟨powerIntervalFromScaled (160197640601660337/500000000000000000:ℚ) (1863367622608,1868160244939), powerIntervalFromScaled (190848972072428533/500000000000000000:ℚ) (2412896998032,2418147394341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (20774655717397,20847112073727), powerIntervalFromScaled (122414859/85658240:ℚ) (21165887270483,21241595219020)⟩,⟨powerIntervalFromScaled (264748249363360337/500000000000000000:ℚ) (3911734112178,3917351305316), powerIntervalFromScaled (299960513897478533/500000000000000000:ℚ) (4703537394308,4708964369610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24458681565318,24563074419730), powerIntervalFromScaled (9916753669/6424368000:ℚ) (24884684689601,24992950749662)⟩,⟨powerIntervalFromScaled (448949541759410337/500000000000000000:ℚ) (8530115716591,8532189254420), powerIntervalFromScaled (487528290429578533/500000000000000000:ℚ) (9633984017646,9634533237315)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19321548264848,19382242751021)⟩,⟨powerIntervalFromScaled (164891002337910047/500000000000000000:ℚ) (1944514640313,1949388930801), powerIntervalFromScaled (196112947097765257/500000000000000000:ℚ) (2511782907243,2517093910729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21165887270483,21241595219020), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21560943889322,21639970455322)⟩,⟨powerIntervalFromScaled (273125681165460047/500000000000000000:ℚ) (4095824678101,4101417857268), powerIntervalFromScaled (308999332312815257/500000000000000000:ℚ) (4914256176928,4919596650726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (24884684689601,24992950749662), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25314542476342,25426752310232)⟩,⟨powerIntervalFromScaled (459065552121360047/500000000000000000:ℚ) (8815364458319,8817063933992), powerIntervalFromScaled (498338425058315257/500000000000000000:ℚ) (9950982814869,9951057569554)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074), powerIntervalFromScaled (83/128:ℚ) (4009052457762,4026456928287)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19321548264848,19382242751021), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19482777906124,19544752252241)⟩,⟨powerIntervalFromScaled (350405305138803297/1000000000000000000:ℚ) (2126667354963,2131706403144), powerIntervalFromScaled (386104635603904889/1000000000000000000:ℚ) (2454131786202,2459408194627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21560943889322,21639970455322), powerIntervalFromScaled (49615595537/34263296000:ℚ) (21759907652532,21840618787504)⟩,⟨powerIntervalFromScaled (574344867586203297/1000000000000000000:ℚ) (4410553546792,4416076666490), powerIntervalFromScaled (615691289130204889/1000000000000000000:ℚ) (4887195139807,4892547507840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25314542476342,25426752310232), powerIntervalFromScaled (32123402903/20557977600:ℚ) (25530917851837,25645126153924)⟩,⟨powerIntervalFromScaled (949704726288203297/1000000000000000000:ℚ) (9266516507783,9267595764433), powerIntervalFromScaled (996142025772204889/1000000000000000000:ℚ) (9943101300421,9943188040626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (4009052457762,4026456928287), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19482777906124,19544752252241), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750)⟩,⟨powerIntervalFromScaled (177481929424378021/500000000000000000:ℚ) (2167634761433,2172707500109), powerIntervalFromScaled (195505367332818511/500000000000000000:ℚ) (2500303990974,2505608269128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49615595537/34263296000:ℚ) (21759907652532,21840618787504), powerIntervalFromScaled (37374109637/25697472000:ℚ) (21959828943813,22042241554640)⟩,⟨powerIntervalFromScaled (291338416744778021/500000000000000000:ℚ) (4505330763580,4510825944202), powerIntervalFromScaled (312218659427318511/500000000000000000:ℚ) (4990023473437,4995329437586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (25530917851837,25645126153924), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25748258070513,25864482624389)⟩,⟨powerIntervalFromScaled (479888926710028021/500000000000000000:ℚ) (9411971280516,9412843344495), powerIntervalFromScaled (503330712914768511/500000000000000000:ℚ) (10098339804879,10098491117857)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (85/128:ℚ) (4215614574367,4232907788715)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19807343288877,19871913442163)⟩,⟨powerIntervalFromScaled (71888034086039633/200000000000000000:ℚ) (2208107617821,2213212476826), powerIntervalFromScaled (79166911675087513/200000000000000000:ℚ) (2545971679669,2551302239858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (21959828943813,22042241554640), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22160708180266,22244839223654)⟩,⟨powerIntervalFromScaled (118190423191139633/200000000000000000:ℚ) (4600104198768,4605568394178), powerIntervalFromScaled (126625427304907513/200000000000000000:ℚ) (5092872442574,5098128754333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25748258070513,25864482624389), powerIntervalFromScaled (9524489317/6046464000:ℚ) (25966563521915,26084822158033)⟩,⟨powerIntervalFromScaled (193959005725139633/200000000000000000:ℚ) (9557340836515,9558002400396), powerIntervalFromScaled (203425085992487513/200000000000000000:ℚ) (10253438768751,10253831707743)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4215614574367,4232907788715), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19807343288877,19871913442163), powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014)⟩,⟨powerIntervalFromScaled (72766817409095289/200000000000000000:ℚ) (2248069631042,2253205091192), powerIntervalFromScaled (400575934964607777/1000000000000000000:ℚ) (2591117854761,2596473165045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22160708180266,22244839223654), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22362545777367,22448412259667)⟩,⟨powerIntervalFromScaled (119834115236875289/200000000000000000:ℚ) (4694854466046,4700284700603), powerIntervalFromScaled (641760586029907777/1000000000000000000:ℚ) (5195722145165,5200925630152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (25966563521915,26084822158033), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26185834594179,26306145189701)⟩,⟨powerIntervalFromScaled (195951222069855289/200000000000000000:ℚ) (9702607153012,9703054994295), powerIntervalFromScaled (1027533879033307777/1000000000000000000:ℚ) (10408466347984,10409104397348)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (87/128:ℚ) (4427642903453,4444772061675)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20134718645191,20201932940765)⟩,⟨powerIntervalFromScaled (14725818306394877/40000000000000000:ℚ) (2287504935768,2292669528144), powerIntervalFromScaled (405234694692868239/1000000000000000000:ℚ) (2635725935185,2641104518640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22362545777367,22448412259667), powerIntervalFromScaled (151445394359/102789888000:ℚ) (22565342148975,22652961126012)⟩,⟨powerIntervalFromScaled (24293283084546877/40000000000000000:ℚ) (4789562534954,4794955903176), powerIntervalFromScaled (650337513217568239/1000000000000000000:ℚ) (5298553027211,5303700584838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26185834594179,26306145189701), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26406071674041,26528452152688)⟩,⟨powerIntervalFromScaled (39586438351794877/40000000000000000:ℚ) (9847752450095,9847983430727), powerIntervalFromScaled (1037886615885168239/1000000000000000000:ℚ) (10563404199920,10564290755993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4427642903453,4444772061675), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20134718645191,20201932940765), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809)⟩,⟨powerIntervalFromScaled (186187066500788767/500000000000000000:ℚ) (2326398082799,2331590388001), powerIntervalFromScaled (409810669801408643/1000000000000000000:ℚ) (2679779745427,2685180179385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (22565342148975,22652961126012), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22769097707346,22858486284250)⟩,⟨powerIntervalFromScaled (307718241689988767/500000000000000000:ℚ) (4884209719411,4889563385635), powerIntervalFromScaled (658857765845508643/1000000000000000000:ℚ) (5401345871891,5406434475019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26406071674041,26528452152688), powerIntervalFromScaled (819326371/513949440:ℚ) (26627275146848,26751743478750)⟩,⟨powerIntervalFromScaled (499754717943288767/500000000000000000:ℚ) (9992759185182,9992770251072), powerIntervalFromScaled (1048183485295508643/1000000000000000000:ℚ) (10718234218075,10719372589639)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (89/128:ℚ) (4645151448013,4662062352742)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20464906169443,20534813203482)⟩,⟨powerIntervalFromScaled (188259982760668701/500000000000000000:ℚ) (2364734028127,2369952675512), powerIntervalFromScaled (414303694468416347/1000000000000000000:ℚ) (2723263505253,2728684420525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22769097707346,22858486284250), powerIntervalFromScaled (2994994083/2015488000:ℚ) (22973812863152,23064988194183)⟩,⟨powerIntervalFromScaled (311741830639118701/500000000000000000:ℚ) (4978777666866,4984088864882), powerIntervalFromScaled (667321193538516347/1000000000000000000:ℚ) (5504081789245,5509108483828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26627275146848,26751743478750), powerIntervalFromScaled (164514926137/102789888000:ℚ) (26849445396572,26976019598116)⟩,⟨powerIntervalFromScaled (504650702614218701/500000000000000000:ℚ) (10137398228231,10137610047700), powerIntervalFromScaled (1058424333931816347/1000000000000000000:ℚ) (10872938526935,10874331935678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4645151448013,4662062352742), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20464906169443,20534813203482), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069)⟩,⟨powerIntervalFromScaled (380582809354267093/1000000000000000000:ℚ) (2402498122669,2407741789570), powerIntervalFromScaled (418713604765922003/1000000000000000000:ℚ) (2766161820054,2771601900134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (22973812863152,23064988194183), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23179488025484,23272467313868)⟩,⟨powerIntervalFromScaled (631473478725167093/1000000000000000000:ℚ) (5073248348030,5078514380713), powerIntervalFromScaled (675727647745822003/1000000000000000000:ℚ) (5606742206404,5611704111118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (26849445396572,26976019598116), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27072582805813,27201280939499)⟩,⟨powerIntervalFromScaled (1019036732067167093/1000000000000000000:ℚ) (10281850361539,10282287953986), powerIntervalFromScaled (1068609010308922003/1000000000000000000:ℚ) (11027499476950,11029151057945)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (91/128:ℚ) (4868153927370,4884791009290)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069), powerIntervalFromScaled (291352211413/205579776000:ℚ) (20797908040710,20870556668812)⟩,⟨powerIntervalFromScaled (38456252028327599/100000000000000000:ℚ) (2439676102621,2444943513550), powerIntervalFromScaled (211520119308478977/500000000000000000:ℚ) (2808459671724,2813917651978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23179488025484,23272467313868), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23386123601874,23480924099632)⟩,⟨powerIntervalFromScaled (63940580522177599/100000000000000000:ℚ) (5167604047131,5172822286053), powerIntervalFromScaled (342038490849478977/500000000000000000:ℚ) (5709308858302,5714203164169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27072582805813,27201280939499), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27296687755817,27427527930111)⟩,⟨powerIntervalFromScaled (102871528325467599/100000000000000000:ℚ) (10426109871836,10426776042384), powerIntervalFromScaled (539368682373428977/500000000000000000:ℚ) (11181899639724,11183812441896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4868153927370,4884791009290), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (20797908040710,20870556668812), powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918)⟩,⟨powerIntervalFromScaled (388458955702179063/1000000000000000000:ℚ) (2476254080371,2481544006199), powerIntervalFromScaled (42728343575621247/100000000000000000:ℚ) (2850142410096,2855617076934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23386123601874,23480924099632), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23593719998302,23690359006084)⟩,⟨powerIntervalFromScaled (647280511818579063/1000000000000000000:ℚ) (5261827352679,5266995237721), powerIntervalFromScaled (69236905037281247/100000000000000000:ℚ) (5811763778877,5816587748873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27296687755817,27427527930111), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27521760626482,27654760995668)⟩,⟨powerIntervalFromScaled (1038336927212879063/1000000000000000000:ℚ) (10570160196760,10571057668532), powerIntervalFromScaled (108880924933121247/100000000000000000:ℚ) (11336121803391,11338298789995)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21133726422987,21209165758566)⟩,⟨powerIntervalFromScaled (392271974581738479/1000000000000000000:ℚ) (2512218535955,2517529793087), powerIntervalFromScaled (53930379711210229/125000000000000000:ℚ) (2891195744828,2896685934863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23593719998302,23690359006084), powerIntervalFromScaled (155343305981/102789888000:ℚ) (23802277619210,23900772486131)⟩,⟨powerIntervalFromScaled (655097471081338479/1000000000000000000:ℚ) (5355901148701,5361016187645), powerIntervalFromScaled (87575463805772729/125000000000000000:ℚ) (5914089292683,5918840261343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27521760626482,27654760995668), powerIntervalFromScaled (11140902259/6852659200:ℚ) (27747801796368,27882980560404)⟩,⟨powerIntervalFromScaled (1047901533899338479/1000000000000000000:ℚ) (10713984986221,10715116400829), powerIntervalFromScaled (137353064734185229/125000000000000000:ℚ) (11490148968153,11492593017253)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21133726422987,21209165758566), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914)⟩,⟨powerIntervalFromScaled (396001437435317981/1000000000000000000:ℚ) (2547556309009,2552887758536), powerIntervalFromScaled (435518887657367179/1000000000000000000:ℚ) (2931605737770,2937110336967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (23802277619210,23900772486131), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24011796867514,24112164990989)⟩,⟨powerIntervalFromScaled (662856557057617981/1000000000000000000:ℚ) (5449808606399,5454868374516), powerIntervalFromScaled (708780820264867179/1000000000000000000:ℚ) (6016268006931,6020943379940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (27747801796368,27882980560404), powerIntervalFromScaled (83881592911/51394944000:ℚ) (27974811642708,28112187047085)⟩,⟨powerIntervalFromScaled (1057408974773417981/1000000000000000000:ℚ) (10857568098014,10858936016061), powerIntervalFromScaled (1108783025874467179/1000000000000000000:ℚ) (11643964342009,11646678246960)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21472363465408,21550642878106)⟩,⟨powerIntervalFromScaled (399647206287392647/1000000000000000000:ℚ) (2582254591190,2587605138032), powerIntervalFromScaled (439510830595745817/1000000000000000000:ℚ) (2971358795747,2976876738553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24011796867514,24112164990989), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24222278144617,24324536970200)⟩,⟨powerIntervalFromScaled (670557645245392647/1000000000000000000:ℚ) (5543533176239,5548535315870), powerIntervalFromScaled (716900239805145817/1000000000000000000:ℚ) (6118282803900,6122880057676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (27974811642708,28112187047085), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28202790541418,28342380877013)⟩,⟨powerIntervalFromScaled (1066859122764792647/1000000000000000000:ℚ) (11000893593643,11002500495218), powerIntervalFromScaled (1118684630486445817/1000000000000000000:ℚ) (11797551336608,11800537806534)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21472363465408,21550642878106), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283)⟩,⟨powerIntervalFromScaled (403209144640633111/1000000000000000000:ℚ) (2616300919018,2621669511053), powerIntervalFromScaled (55427339137918623/125000000000000000:ℚ) (3010441663754,3015971932219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24222278144617,24324536970200), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24433721850419,24537888871639)⟩,⟨powerIntervalFromScaled (678200612561533111/1000000000000000000:ℚ) (5637058580405,5642000800531), powerIntervalFromScaled (90620228829868623/125000000000000000:ℚ) (6220116833712,6224633514988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28202790541418,28342380877013), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28431738867105,28573562470044)⟩,⟨powerIntervalFromScaled (1076251852241633111/1000000000000000000:ℚ) (11143945734252,11145794019436), powerIntervalFromScaled (141066148809931123/125000000000000000:ℚ) (11950893563290,11954155223578)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21813821302461,21894990416583)⟩,⟨powerIntervalFromScaled (406687117446255781/1000000000000000000:ℚ) (2649683167144,2655068794328), powerIntervalFromScaled (44724238340467577/100000000000000000:ℚ) (3048841418498,3054383041391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24433721850419,24537888871639), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24646128383333,24752221141536)⟩,⟨powerIntervalFromScaled (685785337311455781/1000000000000000000:ℚ) (5730368805613,5735248881420), powerIntervalFromScaled (73296545589997577/100000000000000000:ℚ) (6321753507449,6326187232838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28431738867105,28573562470044), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28661656993079,28805732244592)⟩,⟨powerIntervalFromScaled (1085587038980055781/1000000000000000000:ℚ) (11286708976734,11288800966099), powerIntervalFromScaled (113831656620557577/100000000000000000:ℚ) (12103974829236,12107514222014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21813821302461,21894990416583), powerIntervalFromScaled (149579984927/102789888000:ℚ) (21985608682047,22068241335156)⟩,⟨powerIntervalFromScaled (410080991073977361/1000000000000000000:ℚ) (2682389541993,2687791235463), powerIntervalFromScaled (90196338263617591/200000000000000000:ℚ) (3086545462336,3092097514237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24646128383333,24752221141536), powerIntervalFromScaled (26431927611/17131648000:ℚ) (24859498140290,24967534224479)⟩,⟨powerIntervalFromScaled (693311699161177361/1000000000000000000:ℚ) (5823448096287,5828263868724), powerIntervalFromScaled (148182196050077591/200000000000000000:ℚ) (6423176490571,6427524946135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28661656993079,28805732244592), powerIntervalFromScaled (17036179357/10278988800:ℚ) (28892545291360,29038890617645)⟩,⟨powerIntervalFromScaled (1094864560135777361/1000000000000000000:ℚ) (11429167969977,11431505905092), powerIntervalFromScaled (229609323913397591/200000000000000000:ℚ) (12256779133781,12260598718415)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (21985608682047,22068241335156), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22158102054192,22242210747166)⟩,⟨powerIntervalFromScaled (413390633283292759/1000000000000000000:ℚ) (2714408575763,2719825406938), powerIntervalFromScaled (454636488222404847/1000000000000000000:ℚ) (3123541517502,3129103117897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (24859498140290,24967534224479), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25073831516757,25183828563434)⟩,⟨powerIntervalFromScaled (700779579107592759/1000000000000000000:ℚ) (5916280948014,5921030323344), powerIntervalFromScaled (748798269849204847/1000000000000000000:ℚ) (6524369696653,6528630637459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (28892545291360,29038890617645), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29124404132689,29273038004771)⟩,⟨powerIntervalFromScaled (1104084294214592759/1000000000000000000:ℚ) (11571307551232,11573893595168), powerIntervalFromScaled (1157719213982904847/1000000000000000000:ℚ) (12409290664838,12413392818418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22158102054192,22242210747166), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797)⟩,⟨powerIntervalFromScaled (416615913195582837/1000000000000000000:ℚ) (2745729120773,2751160200437), powerIntervalFromScaled (91641325405117931/200000000000000000:ℚ) (3159817620679,3165387933038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25073831516757,25183828563434), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25289128906744,25401104599755)⟩,⟨powerIntervalFromScaled (708188859452082837/1000000000000000000:ℚ) (6008852101335,6013533050679), powerIntervalFromScaled (151325438464277931/200000000000000000:ℚ) (6625317281391,6629488531062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29124404132689,29273038004771), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29357233886538,29508174820130)⟩,⟨powerIntervalFromScaled (1113246121045282837/1000000000000000000:ℚ) (11713112742620,11715948980455), powerIntervalFromScaled (233466842871777931/200000000000000000:ℚ) (12561493795461,12565880813296)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22505207826418,22592306227265)⟩,⟨powerIntervalFromScaled (104939175316765117/250000000000000000:ℚ) (2776340344124,2781784821505), powerIntervalFromScaled (115422990533678119/250000000000000000:ℚ) (3195362117853,3200940348704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25289128906744,25401104599755), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25505390702819,25619362773194)⟩,⟨powerIntervalFromScaled (178884855943340117/250000000000000000:ℚ) (6101146535784,6105757094665), powerIntervalFromScaled (191099404181903119/250000000000000000:ℚ) (6726003636873,6730083087139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29357233886538,29508174820130), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29591034921116,29744301476486)⟩,⟨powerIntervalFromScaled (280587480438190117/250000000000000000:ℚ) (11854568747759,11857657187087), powerIntervalFromScaled (294222871764203119/250000000000000000:ℚ) (12713373080525,12718047176634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22505207826418,22592306227265), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22679820749441,22768432880821)⟩,⟨powerIntervalFromScaled (422812869262144283/1000000000000000000:ℚ) (2806231722661,2811688784500), powerIntervalFromScaled (232546174712957717/500000000000000000:ℚ) (3230163659451,3235749057440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25505390702819,25619362773194), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25722617296114,25838603521919)⟩,⟨powerIntervalFromScaled (722831156902244283/1000000000000000000:ℚ) (6193149464225,6197687732103), powerIntervalFromScaled (386054706767857717/500000000000000000:ℚ) (6826413386111,6830398996347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29591034921116,29744301476486), powerIntervalFromScaled (1695690209/1007744000:ℚ) (29825807603380,29981418385213)⟩,⟨powerIntervalFromScaled (1131395578731944283/1000000000000000000:ℚ) (11995660948503,11999003519942), powerIntervalFromScaled (593195449932557717/500000000000000000:ℚ) (12864913253509,12869876561118)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22679820749441,22768432880821), powerIntervalFromScaled (304736940169/205579776000:ℚ) (22855140710920,22945279198757)⟩,⟨powerIntervalFromScaled (212892145114341747/500000000000000000:ℚ) (2835393038230,2840861907840), powerIntervalFromScaled (7318869472113151/15625000000000000:ℚ) (3264211195735,3269803050682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25722617296114,25838603521919), powerIntervalFromScaled (161839825351/102789888000:ℚ) (25940809076343,26058827282520)⟩,⟨powerIntervalFromScaled (365031972447991747/500000000000000000:ℚ) (6284846327408,6289310467210), powerIntervalFromScaled (24367576705985677/31250000000000000:ℚ) (6926531377789,6930421174554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (29825807603380,29981418385213), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30061552299046,30219525956308)⟩,⟨powerIntervalFromScaled (570191487811291747/500000000000000000:ℚ) (12136374901799,12139973459501), powerIntervalFromScaled (37369760061573177/31250000000000000:ℚ) (13016099223394,13021353795435)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (22855140710920,22945279198757), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416)⟩,⟨powerIntervalFromScaled (4286708384722721/10000000000000000:ℚ) (2863814373191,2869294309511), powerIntervalFromScaled (471637711231555831/1000000000000000000:ℚ) (3297493972462,3303091614407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (25940809076343,26058827282520), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26159966431805,26280034490025)⟩,⟨powerIntervalFromScaled (7372376750145721/10000000000000000:ℚ) (6376222788784,6380611026430), powerIntervalFromScaled (787356613092455831/1000000000000000000:ℚ) (7026342681258,7030134757829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30061552299046,30219525956308), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30298269372594,30458624598399)⟩,⟨powerIntervalFromScaled (11493119972848721/10000000000000000:ℚ) (12276696336651,12280552658810), powerIntervalFromScaled (1205215623929855831/1000000000000000000:ℚ) (13166916071677,13172463881281)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23207902785641,23301131988197)⟩,⟨powerIntervalFromScaled (107868097383138119/250000000000000000:ℚ) (2891486106199,2896976402836), powerIntervalFromScaled (237391202294313171/500000000000000000:ℚ) (3330001526769,3335604325013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26159966431805,26280034490025), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26380089749401,26502225577911)⟩,⟨powerIntervalFromScaled (186088058924088119/250000000000000000:ℚ) (6467264729525,6471575353454), powerIntervalFromScaled (397445881780013171/500000000000000000:ℚ) (7125832581718,7129525097620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30298269372594,30458624598399), powerIntervalFromScaled (58303119043/34263296000:ℚ) (30535959187279,30698714718756)⟩,⟨powerIntervalFromScaled (289545632443813119/250000000000000000:ℚ) (12416611151173,12420726940541), powerIntervalFromScaled (607270338822263171/500000000000000000:ℚ) (13317349049460,13323191990458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23207902785641,23301131988197), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23385345414955,23480139037559)⟩,⟨powerIntervalFromScaled (434188820160033883/1000000000000000000:ℚ) (2918398908225,2923898892494), powerIntervalFromScaled (477841587759024631/1000000000000000000:ℚ) (3361723683289,3367331045425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26380089749401,26502225577911), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26601179414642,26725400978114)⟩,⟨powerIntervalFromScaled (751407516536033883/1000000000000000000:ℚ) (6557958243774,6562189604459), powerIntervalFromScaled (802367781814524631/1000000000000000000:ℚ) (7224986575625,7228577756154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (30535959187279,30698714718756), powerIntervalFromScaled (87779504533/51394944000:ℚ) (30774622105140,30939796723300)⟩,⟨powerIntervalFromScaled (1166994460323833883/1000000000000000000:ℚ) (12556105409763,12560482294156), powerIntervalFromScaled (1223807356333124631/1000000000000000000:ℚ) (13467383574656,13473523462081)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23385345414955,23480139037559), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23563496114880,23659866907032)⟩,⟨powerIntervalFromScaled (218410004146555489/500000000000000000:ℚ) (2944543738809,2950052770761), powerIntervalFromScaled (19232604941944467/40000000000000000:ℚ) (3392650550484,3398261921422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26601179414642,26725400978114), powerIntervalFromScaled (54812811033/34263296000:ℚ) (26823235811660,26949561121043)⟩,⟨powerIntervalFromScaled (379201704130905489/500000000000000000:ℚ) (6648289634077,6652440143543), powerIntervalFromScaled (32391381797988467/40000000000000000:ℚ) (7323790366265,7327278502012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (30774622105140,30939796723300), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31014258487005,31181871016611)⟩,⟨powerIntervalFromScaled (587873838655805489/500000000000000000:ℚ) (12695165340351,12699804873163), powerIntervalFromScaled (49320621380260467/40000000000000000:ℚ) (13617005229277,13623443799861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23563496114880,23659866907032), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219)⟩,⟨powerIntervalFromScaled (109841458258921119/250000000000000000:ℚ) (2969911842524,2975429313972), powerIntervalFromScaled (483702876071364969/1000000000000000000:ℚ) (3422772517179,3428387378166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (26823235811660,26949561121043), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27046259323217,27174706435590)⟩,⟨powerIntervalFromScaled (191334950678421119/250000000000000000:ℚ) (6738245407009,6742313538345), powerIntervalFromScaled (817141931308464969/1000000000000000000:ℚ) (7422229859519,7425613305889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31014258487005,31181871016611), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31254868692507,31424938001941)⟩,⟨powerIntervalFromScaled (296110517562046119/250000000000000000:ℚ) (12833777331735,12838680992453), powerIntervalFromScaled (1242165087943564969/1000000000000000000:ℚ) (13766199756812,13772938669489)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24102199193538,24203378297564)⟩,⟨powerIntervalFromScaled (106561038413175871/250000000000000000:ℚ) (2839914788228,2845385447553), powerIntervalFromScaled (1971460606645093/3906250000000000:ℚ) (3644289447536,3649917749060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27046259323217,27174706435590), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27495209214218,27627954287587)⟩,⟨powerIntervalFromScaled (189158642959825871/250000000000000000:ℚ) (6625412669916,6629583833719), powerIntervalFromScaled (26473484821982619/31250000000000000:ℚ) (7828108731760,7831039754613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31254868692507,31424938001941), powerIntervalFromScaled (89078808407/51394944000:ℚ) (31739012006989,31914051655062)⟩,⟨powerIntervalFromScaled (294373877192075871/250000000000000000:ℚ) (12722991587504,12727683958334), powerIntervalFromScaled (19933769547670997/15625000000000000:ℚ) (14318485636652,14326357733963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24102199193538,24203378297564), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165)⟩,⟨powerIntervalFromScaled (430594566446608391/1000000000000000000:ℚ) (2882806360547,2888293451261), powerIntervalFromScaled (2040734877511971/4000000000000000:ℚ) (3702957981153,3708586341155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27495209214218,27627954287587), powerIntervalFromScaled (10480418299/6424368000:ℚ) (27948032122757,28085147935333)⟩,⟨powerIntervalFromScaled (769895568514608391/1000000000000000000:ℚ) (6797539408483,6801552236046), powerIntervalFromScaled (3447062629579171/4000000000000000:ℚ) (8028272905151,8030968869903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (31739012006989,31914051655062), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32227054901952,32407140882413)⟩,⟨powerIntervalFromScaled (1194275847791708391/1000000000000000000:ℚ) (12991136244163,12996342537725), powerIntervalFromScaled (5175859808411171/4000000000000000:ℚ) (14620639151422,14629145125453)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165), powerIntervalFromScaled (158503137431/102789888000:ℚ) (24830398386263,24938168916188)⟩,⟨powerIntervalFromScaled (434601074753811147/1000000000000000000:ℚ) (2922490309467,2927991733167), powerIntervalFromScaled (515328380663616861/1000000000000000000:ℚ) (3758211636476,3763838751706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (27948032122757,28085147935333), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28404731062690,28546290756496)⟩,⟨powerIntervalFromScaled (782916326778411147/1000000000000000000:ℚ) (6967927314071,6971776846979), powerIntervalFromScaled (876140564694416861/1000000000000000000:ℚ) (8226743812802,8229199182444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32227054901952,32407140882413), powerIntervalFromScaled (30126037427/17131648000:ℚ) (32719000212091,32904208863041)⟩,⟨powerIntervalFromScaled (1210818604697911147/1000000000000000000:ℚ) (13257238200730,13262962897089), powerIntervalFromScaled (1311932375348916861/1000000000000000000:ℚ) (14920853047774,14929998319840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (24830398386263,24938168916188), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25198757549956,25309901626587)⟩,⟨powerIntervalFromScaled (438262768618209759/1000000000000000000:ℚ) (2958911638081,2964425490826), powerIntervalFromScaled (260063432766029091/500000000000000000:ℚ) (3809984706761,3815609528238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28404731062690,28546290756496), powerIntervalFromScaled (14190441711/8565824000:ℚ) (28865309026927,29011386105533)⟩,⟨powerIntervalFromScaled (795696036260909759/1000000000000000000:ℚ) (7136478372755,7140160109118), powerIntervalFromScaled (445137656713329091/500000000000000000:ℚ) (8423416944333,8425626684858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (32719000212091,32904208863041), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33214850753692,33405258755575)⟩,⟨powerIntervalFromScaled (1227122951201009759/1000000000000000000:ℚ) (13521196692954,13527443712947), powerIntervalFromScaled (664831289215429091/500000000000000000:ℚ) (15219019780581,15228809166441)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25198757549956,25309901626587), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25569959086092,25684528918295)⟩,⟨powerIntervalFromScaled (220789377109902063/500000000000000000:ℚ) (2992019649192,2997544205158), powerIntervalFromScaled (524578158797753687/1000000000000000000:ℚ) (3858215596478,3863837313149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (28865309026927,29011386105533), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29329768987741,29480437314023)⟩,⟨powerIntervalFromScaled (404116950958452063/500000000000000000:ℚ) (7303097410224,7306607296589), powerIntervalFromScaled (904168998370553687/1000000000000000000:ℚ) (8618190587120,8620150159506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33214850753692,33405258755575), powerIntervalFromScaled (18335483231/10278988800:ℚ) (33714609324878,33910293698498)⟩,⟨powerIntervalFromScaled (621594037296702063/500000000000000000:ℚ) (13782913255903,13789685969386), powerIntervalFromScaled (1347154636818053687/1000000000000000000:ℚ) (15515034110753,15525471828710)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25569959086092,25684528918295), powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405)⟩,⟨powerIntervalFromScaled (444548153325244583/1000000000000000000:ℚ) (3021767884762,3027301579738), powerIntervalFromScaled (528681263080026159/1000000000000000000:ℚ) (3902846757376,3908464779617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29329768987741,29480437314023), powerIntervalFromScaled (4322097707/2569747200:ℚ) (29798113897059,29953447690995)⟩,⟨powerIntervalFromScaled (820529143490144583/1000000000000000000:ℚ) (7467691992862,7471026416068), powerIntervalFromScaled (917820731239026159/1000000000000000000:ℚ) (8810965731905,8812671084040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (33714609324878,33910293698498), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34218278705858,34419316810422)⟩,⟨powerIntervalFromScaled (1259013177203844583/1000000000000000000:ℚ) (14042291659856,14049592893959), powerIntervalFromScaled (1364407643181726159/1000000000000000000:ℚ) (15808793042067,15819882721082)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26320897183404,26442476104355)⟩,⟨powerIntervalFromScaled (223585051383079963/500000000000000000:ℚ) (3048114075019,3053655489745), powerIntervalFromScaled (53243519820135469/100000000000000000:ℚ) (3943824632873,3949438575837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (29798113897059,29953447690995), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30270346686762,30430420523255)⟩,⟨powerIntervalFromScaled (416290497501979963/500000000000000000:ℚ) (7630172336092,7633328115071), powerIntervalFromScaled (93122964009135469/100000000000000000:ℚ) (9001645985125,9003093543682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34218278705858,34419316810422), powerIntervalFromScaled (92976720029/51394944000:ℚ) (34725861659164,34932331190353)⟩,⟨powerIntervalFromScaled (637298737941929963/500000000000000000:ℚ) (14299237850014,14307069897402), powerIntervalFromScaled (138142070680115469/100000000000000000:ℚ) (16100195761654,16111940449477)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26320897183404,26442476104355), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26700637667778,26825800394100)⟩,⟨powerIntervalFromScaled (449443753942471231/1000000000000000000:ℚ) (3071020096673,3076567940023), powerIntervalFromScaled (53583900061377789/100000000000000000:ℚ) (3981099610193,3986709277010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30270346686762,30430420523255), powerIntervalFromScaled (43870629007/25697472000:ℚ) (30746470268962,30911359075695)⟩,⟨powerIntervalFromScaled (844388704278271231/1000000000000000000:ℚ) (7790451219363,7793425596893), powerIntervalFromScaled (94439486877327789/100000000000000000:ℚ) (9190137487324,9191324149585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (34725861659164,34932331190353), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35237360929888,35449339917948)⟩,⟨powerIntervalFromScaled (1289940201518471231/1000000000000000000:ℚ) (14553659889717,14562024516849), powerIntervalFromScaled (139819295299857789/100000000000000000:ℚ) (16389143583880,16401545755185)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26700637667778,26825800394100), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (207341883388787231/500000000000000000:ℚ) (2726952213637,2732374817226), powerIntervalFromScaled (577805042770478729/1000000000000000000:ℚ) (4449834561849,4455346475943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (30746470268962,30911359075695), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (409633513447987231/500000000000000000:ℚ) (7450741780733,7454094531409), powerIntervalFromScaled (1006203546521778729/1000000000000000000:ℚ) (10091570428087,10091711277965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35237360929888,35449339917948), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (634178046494287231/500000000000000000:ℚ) (14196153217121,14203771448567), powerIntervalFromScaled (1467224181180678729/1000000000000000000:ℚ) (17595627460194,17610857871549)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T5Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T5Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T5Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T5Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T5Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T5Pack4Fast.wy smallRowParametersB0T5Pack4Fast.wz smallRowParametersB0T5Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T6Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6740566273129/8000000000000:ℚ),(5261414273129/8000000000000:ℚ),(-9077/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (227931016364082311/250000000000000000:ℚ) (8724705180447,8726525092380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (219255316506507311/250000000000000000:ℚ) (8238954191908,8241394519032)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467), powerIntervalFromScaled (7463809213/25697472000:ℚ) (736339282958,745499349759)⟩,⟨powerIntervalFromScaled (197524267866835241/250000000000000000:ℚ) (7062473931795,7066230098626), powerIntervalFromScaled (884466720057969547/1000000000000000000:ℚ) (8342413890948,8344725656519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347)⟩,⟨powerIntervalFromScaled (168312849727135241/250000000000000000:ℚ) (5576438465379,5581419796183), powerIntervalFromScaled (782496295047369547/1000000000000000000:ℚ) (6962409624327,6966264545774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1484678305752,1498160269495)⟩,⟨powerIntervalFromScaled (178707744873435241/250000000000000000:ℚ) (6092231489995,6096848941719), powerIntervalFromScaled (823274132676469547/1000000000000000000:ℚ) (7504600035069,7507894348263)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (736339282958,745499349759), powerIntervalFromScaled (16410832111/51394944000:ℚ) (899256391408,909581107358)⟩,⟨powerIntervalFromScaled (16760218830686403/20000000000000000:ℚ) (7703745409291,7706818551189), powerIntervalFromScaled (110687531673070701/125000000000000000:ℚ) (8356808434897,8359102157649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2128421843290,2144086330084)⟩,⟨powerIntervalFromScaled (14291208385234403/20000000000000000:ℚ) (6088827876390,6093447954429), powerIntervalFromScaled (96154948797783201/125000000000000000:ℚ) (6788991427450,6793012276648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1484678305752,1498160269495), powerIntervalFromScaled (437175413/1007744000:ℚ) (1716779906805,1731177370942)⟩,⟨powerIntervalFromScaled (15117026303518403/20000000000000000:ℚ) (6615290673575,6619470937488), powerIntervalFromScaled (101333293888145701/125000000000000000:ℚ) (7335566277141,7339041995204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (899256391408,909581107358), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833)⟩,⟨powerIntervalFromScaled (424263243918298771/500000000000000000:ℚ) (7846871643904,7849780961889), powerIntervalFromScaled (447700914332949861/500000000000000000:ℚ) (8495117586881,8497236026223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2128421843290,2144086330084), powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433)⟩,⟨powerIntervalFromScaled (359407693438298771/500000000000000000:ℚ) (6142425811435,6147004195497), powerIntervalFromScaled (386242641738849861/500000000000000000:ℚ) (6831319572728,6835300539708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1716779906805,1731177370942), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1966674951232,1981891272991)⟩,⟨powerIntervalFromScaled (379709933610398771/500000000000000000:ℚ) (6661447347876,6665585923482), powerIntervalFromScaled (406824738563099861/500000000000000000:ℚ) (7375449073042,7378882520549)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1276864553479,1289380539872)⟩,⟨powerIntervalFromScaled (854986210191632831/1000000000000000000:ℚ) (7935214785420,7938020990398), powerIntervalFromScaled (901267759969781887/1000000000000000000:ℚ) (8577399977973,8579412503524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936)⟩,⟨powerIntervalFromScaled (719366674685232831/1000000000000000000:ℚ) (6149381219725,6153954140650), powerIntervalFromScaled (772034791876781887/1000000000000000000:ℚ) (6825439493565,6829426024860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1966674951232,1981891272991), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2234490022858,2250416390706)⟩,⟨powerIntervalFromScaled (758882625108232831/1000000000000000000:ℚ) (6654491886783,6658636775845), powerIntervalFromScaled (812537922890681887/1000000000000000000:ℚ) (7360580035562,7364029280909)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1276864553479,1289380539872), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1382169666489,1395193764146)⟩,⟨powerIntervalFromScaled (868414035681282227/1000000000000000000:ℚ) (8119871118950,8122456964247), powerIntervalFromScaled (223149129384603617/250000000000000000:ℚ) (8455857560449,8458026107144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2762693842335,2779588279476)⟩,⟨powerIntervalFromScaled (729974584148282227/1000000000000000000:ℚ) (6283710766853,6288175837206), powerIntervalFromScaled (189348809992253617/250000000000000000:ℚ) (6635247532510,6639409831725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2234490022858,2250416390706), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2375155232085,2391392179195)⟩,⟨powerIntervalFromScaled (768794194176382227/1000000000000000000:ℚ) (6783189495069,6787215779579), powerIntervalFromScaled (199208492650128617/250000000000000000:ℚ) (7151549445923,7155215880404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1382169666489,1395193764146), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856)⟩,⟨powerIntervalFromScaled (868540771018120401/1000000000000000000:ℚ) (8121620472193,8124204199005), powerIntervalFromScaled (446286572683530749/500000000000000000:ℚ) (8455530715917,8457699678595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2762693842335,2779588279476), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161)⟩,⟨powerIntervalFromScaled (727372051887620401/1000000000000000000:ℚ) (6250667884527,6255159894826), powerIntervalFromScaled (377260363891230749/500000000000000000:ℚ) (6598106991128,6602302649720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2375155232085,2391392179195), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2520344855457,2536860879923)⟩,⟨powerIntervalFromScaled (765393289511420401/1000000000000000000:ℚ) (6738940573367,6743008060922), powerIntervalFromScaled (396637294403730749/500000000000000000:ℚ) (7104442301533,7108156402977)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1605992878633,1619973325296)⟩,⟨powerIntervalFromScaled (867659107276867579/1000000000000000000:ℚ) (8109453210091,8112051659664), powerIntervalFromScaled (891542563905455561/1000000000000000000:ℚ) (8441122760752,8443310041628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3040834069807,3058038818134)⟩,⟨powerIntervalFromScaled (723852557993067579/1000000000000000000:ℚ) (6206072348878,6210600294695), powerIntervalFromScaled (750728909447755561/1000000000000000000:ℚ) (6549217256403,6553456340282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2520344855457,2536860879923), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2670072911143,2686835146186)⟩,⟨powerIntervalFromScaled (760972925187867579/1000000000000000000:ℚ) (6681567351249,6685687601562), powerIntervalFromScaled (788695404108055561/1000000000000000000:ℚ) (7043986344958,7047760921395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1605992878633,1619973325296), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258)⟩,⟨powerIntervalFromScaled (27055321127918343/31250000000000000:ℚ) (8083406508169,8086036381289), powerIntervalFromScaled (88950621136919719/100000000000000000:ℚ) (8412677025796,8414900362117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3040834069807,3058038818134), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651)⟩,⟨powerIntervalFromScaled (11240907644595109/15625000000000000:ℚ) (6150030029061,6154602439763), powerIntervalFromScaled (74602209225179719/100000000000000000:ℚ) (6488693414774,6492985484989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2670072911143,2686835146186), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2824353075463,2841327319291)⟩,⟨powerIntervalFromScaled (11805228702970109/15625000000000000:ℚ) (6611199670765,6615383605954), powerIntervalFromScaled (78309820811819719/100000000000000000:ℚ) (6970317011003,6974164208077)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1847547719883,1862393788211)⟩,⟨powerIntervalFromScaled (215718920902915787/250000000000000000:ℚ) (8043542999535,8046220716920), powerIntervalFromScaled (886465734065842411/1000000000000000000:ℚ) (8370262404786,8372539229450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3333042095131,3350442867861)⟩,⟨powerIntervalFromScaled (178517693911665787/250000000000000000:ℚ) (6082669781656,6087294604051), powerIntervalFromScaled (740402754618542411/1000000000000000000:ℚ) (6416673519166,6421027515816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2824353075463,2841327319291), powerIntervalFromScaled (19313605097/34263296000:ℚ) (2983198700118,3000349444361)⟩,⟨powerIntervalFromScaled (187270029499165787/250000000000000000:ℚ) (6527995216026,6532252976671), powerIntervalFromScaled (776484980026742411/1000000000000000000:ℚ) (6883597505992,6887528663276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1847547719883,1862393788211), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424)⟩,⟨powerIntervalFromScaled (34359076827041967/40000000000000000:ℚ) (7989950927017,7992692490038), powerIntervalFromScaled (220605749862087333/250000000000000000:ℚ) (8313973532528,8316320835076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3333042095131,3350442867861), powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146)⟩,⟨powerIntervalFromScaled (28312516112153967/40000000000000000:ℚ) (6004143762710,6008828245199), powerIntervalFromScaled (183468390480887333/250000000000000000:ℚ) (6333318918463,6337743045224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19313605097/34263296000:ℚ) (2983198700118,3000349444361), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3146622828131,3163913284954)⟩,⟨powerIntervalFromScaled (29664449208921967/40000000000000000:ℚ) (6432139978243,6436480779670), powerIntervalFromScaled (192214475356212333/250000000000000000:ℚ) (6784019276421,6788044784048)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2243409339972,2259356623023)⟩,⟨powerIntervalFromScaled (420198694951135161/500000000000000000:ℚ) (7736152563533,7739188964783), powerIntervalFromScaled (884534318242089007/1000000000000000000:ℚ) (8343355120529,8345665707476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146), powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043)⟩,⟨powerIntervalFromScaled (342399315950135161/500000000000000000:ℚ) (5718202031408,5723090342672), powerIntervalFromScaled (733591591096389007/1000000000000000000:ℚ) (6329727078663,6334154189902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3146622828131,3163913284954), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3487257310521,3504711839433)⟩,⟨powerIntervalFromScaled (357930934130635161/500000000000000000:ℚ) (6105205561810,6109812975781), powerIntervalFromScaled (767373580007189007/1000000000000000000:ℚ) (6764694627824,6768738187900)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2243409339972,2259356623023), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397)⟩,⟨powerIntervalFromScaled (826698737674763607/1000000000000000000:ℚ) (7550728135767,7553971929436), powerIntervalFromScaled (870371210305269033/1000000000000000000:ℚ) (8146899943993,8149452992925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847)⟩,⟨powerIntervalFromScaled (667047380929763607/1000000000000000000:ℚ) (5500748266906,5505777016555), powerIntervalFromScaled (714924328659569033/1000000000000000000:ℚ) (6093405953091,6098022497895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3487257310521,3504711839433), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3846355229066,3863811951120)⟩,⟨powerIntervalFromScaled (694955504802463607/1000000000000000000:ℚ) (5843841491682,5848642870623), powerIntervalFromScaled (745986413250369033/1000000000000000000:ℚ) (6488235319606,6492527787588)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695)⟩,⟨powerIntervalFromScaled (776695602086933071/1000000000000000000:ℚ) (6886353997829,6890282511896), powerIntervalFromScaled (172137569691451027/200000000000000000:ℚ) (8013454967952,8016168597355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394)⟩,⟨powerIntervalFromScaled (610103954717033071/1000000000000000000:ℚ) (4821866615269,4827246751261), powerIntervalFromScaled (140223596041191027/200000000000000000:ℚ) (5920498801018,5925245106484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3846355229066,3863811951120), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4620316071327,4637254378480)⟩,⟨powerIntervalFromScaled (630430018508433071/1000000000000000000:ℚ) (5060878101553,5066150202341), powerIntervalFromScaled (145807399989451027/200000000000000000:ℚ) (6271800314262,6276275125904)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (162086825340928823/250000000000000000:ℚ) (5274634002969,5279794843953), powerIntervalFromScaled (405979980903762769/500000000000000000:ℚ) (7352852592235,7356310029616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (322654021322562769/500000000000000000:ℚ) (5238174621230,5243355390716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4620316071327,4637254378480), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (332829196433762769/500000000000000000:ℚ) (5483848117208,5488887238016)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8489964557589,8496553888090)⟩,⟨powerIntervalFromScaled (278034611191/1000000000000:ℚ) (1511416068728,1515788499822), powerIntervalFromScaled (362854330063614839/500000000000000000:ℚ) (6229578197638,6234087263001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870)⟩,⟨powerIntervalFromScaled (103845053613/1000000000000:ℚ) (353181630899,354991500254), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220)⟩,⟨powerIntervalFromScaled (20863481489/500000000000:ℚ) (91933201509,92594643709), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8489964557589,8496553888090), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (135434134449464759/250000000000000000:ℚ) (4045950542852,4051551501418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (91750596693964759/250000000000000000:ℚ) (2277027939233,2282184894094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (117419420557137333/250000000000000000:ℚ) (3277284725304,3282878914984)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16564524453756,16604380683347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67880511364157311/250000000000000000:ℚ) (1459447496895,1463747882796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (98011505804457311/250000000000000000:ℚ) (2510082699823,2515392712254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19852397046237,19917329557571)⟩,⟨powerIntervalFromScaled (52971720434360337/500000000000000000:ℚ) (363767280263,365614888016), powerIntervalFromScaled (150704233219757311/250000000000000000:ℚ) (4737092273241,4742506423423)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16564524453756,16604380683347), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18182846246456,18234688613664)⟩,⟨powerIntervalFromScaled (7677356929038767/500000000000000000:ℚ) (21015867038,21214883472), powerIntervalFromScaled (138735240229915257/500000000000000000:ℚ) (1506891289435,1511257557828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099)⟩,⟨powerIntervalFromScaled (67499730040838767/500000000000000000:ℚ) (520240822434,522597247077), powerIntervalFromScaled (191292549951665257/500000000000000000:ℚ) (2421180260204,2426435967775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19852397046237,19917329557571), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21628127256481,21707721662816)⟩,⟨powerIntervalFromScaled (172070986553088767/500000000000000000:ℚ) (2070792210323,2075783356957), powerIntervalFromScaled (312386892687515257/500000000000000000:ℚ) (4993993137014,4999297244403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18182846246456,18234688613664), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013)⟩,⟨powerIntervalFromScaled (74257422745433111/1000000000000000000:ℚ) (215276663597,216543672841), powerIntervalFromScaled (355372600421516347/1000000000000000000:ℚ) (2171320395468,2176396106691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325)⟩,⟨powerIntervalFromScaled (178562454898333111/1000000000000000000:ℚ) (786139724729,789202264008), powerIntervalFromScaled (443223290752716347/1000000000000000000:ℚ) (3008483327549,3014012996960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21628127256481,21707721662816), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23483691248017,23579354724059)⟩,⟨powerIntervalFromScaled (418785523747933111/1000000000000000000:ℚ) (2766863217533,2772303602465), powerIntervalFromScaled (718757846526116347/1000000000000000000:ℚ) (6141699991021,6146278944486)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21657357216661,21737198990501)⟩,⟨powerIntervalFromScaled (1311912401333721/10000000000000000:ℚ) (498723142985,501014457202), powerIntervalFromScaled (43146324079647577/100000000000000000:ℚ) (2891395601859,2896885865273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311)⟩,⟨powerIntervalFromScaled (2183309832114721/10000000000000000:ℚ) (1057811792245,1061450891986), powerIntervalFromScaled (50018253657747577/100000000000000000:ℚ) (3596303979166,3601931160362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23483691248017,23579354724059), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25419402623608,25532579852730)⟩,⟨powerIntervalFromScaled (4915258921819721/10000000000000000:ℚ) (3504803981846,3510426302687), powerIntervalFromScaled (81100132701937577/100000000000000000:ℚ) (7340041247890,7343512239529)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21657357216661,21737198990501), powerIntervalFromScaled (25246459837/17131648000:ℚ) (22575783207023,22663492649629)⟩,⟨powerIntervalFromScaled (62187985803446119/250000000000000000:ℚ) (1282437578622,1286470660053), powerIntervalFromScaled (205509235365913171/500000000000000000:ℚ) (2691446715576,2696852750018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585)⟩,⟨powerIntervalFromScaled (79222322626546119/250000000000000000:ℚ) (1833346258221,1838107308078), powerIntervalFromScaled (234733952213713171/500000000000000000:ℚ) (3275124147117,3280717956460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25419402623608,25532579852730), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26417408642436,26539895910383)⟩,⟨powerIntervalFromScaled (156239120977121119/250000000000000000:ℚ) (4996149057988,5001452154953), powerIntervalFromScaled (399329398403613171/500000000000000000:ℚ) (7175739278258,7179381051082)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (22575783207023,22663492649629), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861)⟩,⟨powerIntervalFromScaled (277952967795108391/1000000000000000000:ℚ) (1510760952638,1515132492757), powerIntervalFromScaled (13917822744713869/31250000000000000:ℚ) (3030021416630,3035557567633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585), powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497)⟩,⟨powerIntervalFromScaled (335896747058608391/1000000000000000000:ℚ) (1997972523070,2002897769190), powerIntervalFromScaled (15408702015451369/31250000000000000:ℚ) (3521158504970,3526781959885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26417408642436,26539895910383), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27435564314096,27567736342454)⟩,⟨powerIntervalFromScaled (662115511336408391/1000000000000000000:ℚ) (5440817079287,5445882247231), powerIntervalFromScaled (13142651871720997/15625000000000000:ℚ) (7746106149521,7749131224533)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24472672290402,24577191785138)⟩,⟨powerIntervalFromScaled (306643792272309759/1000000000000000000:ℚ) (1746522808385,1751188269461), powerIntervalFromScaled (479230667558616861/1000000000000000000:ℚ) (3376159720741,3381769008001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238)⟩,⟨powerIntervalFromScaled (353930643707209759/1000000000000000000:ℚ) (2158327243304,2163392432541), powerIntervalFromScaled (515724619368616861/1000000000000000000:ℚ) (3762478177797,3768105145024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27435564314096,27567736342454), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28473905958667,28616141847657)⟩,⟨powerIntervalFromScaled (698779361401509759/1000000000000000000:ℚ) (5891369921254,5896137333687), powerIntervalFromScaled (883125673810516861/1000000000000000000:ℚ) (8323748394799,8326083500128)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24472672290402,24577191785138), powerIntervalFromScaled (158894827447/102789888000:ℚ) (24959430419246,25068379695842)⟩,⟨powerIntervalFromScaled (184485114132202063/500000000000000000:ℚ) (2295074130406,2300244194872), powerIntervalFromScaled (462963236552453687/1000000000000000000:ℚ) (3208358843995,3213939818905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434)⟩,⟨powerIntervalFromScaled (202567747132602063/500000000000000000:ℚ) (2634773524503,2640151623195), powerIntervalFromScaled (493672317511653687/1000000000000000000:ℚ) (3527420538659,3533044397026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28473905958667,28616141847657), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29000657712017,29148069045051)⟩,⟨powerIntervalFromScaled (384546797545452063/500000000000000000:ℚ) (6787089450478,6791112082303), powerIntervalFromScaled (870932171473353687/1000000000000000000:ℚ) (8154652228359,8157195845498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (158894827447/102789888000:ℚ) (24959430419246,25068379695842), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25451212370683,25564683474399)⟩,⟨powerIntervalFromScaled (383495286640644583/1000000000000000000:ℚ) (2429688070627,2434949188314), powerIntervalFromScaled (478944309579426159/1000000000000000000:ℚ) (3373182107604,3378791005522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733)⟩,⟨powerIntervalFromScaled (413925115464344583/1000000000000000000:ℚ) (2719590891375,2725010118106), powerIntervalFromScaled (503749766912826159/1000000000000000000:ℚ) (3634230005254,3639858152372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29000657712017,29148069045051), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29532469317405,29685152483255)⟩,⟨powerIntervalFromScaled (787618015917744583/1000000000000000000:ℚ) (7029786536200,7033575202241), powerIntervalFromScaled (890991210465026159/1000000000000000000:ℚ) (8433417866841,8435614928273)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25451212370683,25564683474399), powerIntervalFromScaled (161861254817/102789888000:ℚ) (25948022814711,26066108352165)⟩,⟨powerIntervalFromScaled (198945421183179963/500000000000000000:ℚ) (2565519651188,2570861077052), powerIntervalFromScaled (49479842298235469/100000000000000000:ℚ) (3539304894454,3544929471797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733), powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674)⟩,⟨powerIntervalFromScaled (211234297792929963/500000000000000000:ℚ) (2802859336236,2808315002747), powerIntervalFromScaled (51358133083325469/100000000000000000:ℚ) (3739418729726,3745046408617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29532469317405,29685152483255), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30069345155186,30227397072663)⟩,⟨powerIntervalFromScaled (403008268519279963/500000000000000000:ℚ) (7273540047548,7277080846654), powerIntervalFromScaled (91092729503215469/100000000000000000:ℚ) (8713452070634,8715286831711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (161861254817/102789888000:ℚ) (25948022814711,26066108352165), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26449866382615,26572659517614)⟩,⟨powerIntervalFromScaled (412156317073171231/1000000000000000000:ℚ) (2702452892480,2707864139291), powerIntervalFromScaled (51052491296517789/100000000000000000:ℚ) (3706614220234,3712242536606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759)⟩,⟨powerIntervalFromScaled (430765201736071231/1000000000000000000:ℚ) (2884492910274,2889980627051), powerIntervalFromScaled (52316617417967789/100000000000000000:ℚ) (3842895196434,3848517999778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30069345155186,30227397072663), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30611289571879,30774807686154)⟩,⟨powerIntervalFromScaled (824288551120671231/1000000000000000000:ℚ) (7518254352099,7521533756073), powerIntervalFromScaled (93073972981917789/100000000000000000:ℚ) (8994656105845,8996113224186)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26449866382615,26572659517614), powerIntervalFromScaled (3231915337/2015488000:ℚ) (26956747667640,27084342117073)⟩,⟨powerIntervalFromScaled (3330399561201961/7812500000000000:ℚ) (2840376964656,2845847806290), powerIntervalFromScaled (526123128933178729/1000000000000000000:ℚ) (3875001435471,3880621854771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832)⟩,⟨powerIntervalFromScaled (13712944189810969/31250000000000000:ℚ) (2964409229236,2969924898309), powerIntervalFromScaled (532503476809078729/1000000000000000000:ℚ) (3944571238318,3950185100900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30611289571879,30774807686154), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31158306880714,31327389159701)⟩,⟨powerIntervalFromScaled (6581511427814461/7812500000000000:ℚ) (7763836407146,7766841258439), powerIntervalFromScaled (950427833195978729/1000000000000000000:ℚ) (9276933720389,9277998253501)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3231915337/2015488000:ℚ) (26956747667640,27084342117073), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (220147383381887231/500000000000000000:ℚ) (2979185752885,2984706226724), powerIntervalFromScaled (108318486605765927/200000000000000000:ℚ) (4044361902145,4049963093125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (223307462689637231/500000000000000000:ℚ) (3042529319081,3048069126594), powerIntervalFromScaled (108318486605765927/200000000000000000:ℚ) (4044361902145,4049963093125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31158306880714,31327389159701), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (430225344035587231/500000000000000000:ℚ) (8010195624082,8012913133380), powerIntervalFromScaled (193998187356025927/200000000000000000:ℚ) (9560191020664,9560848423472)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T6Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T6Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (343089543322,348617094185)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (1017471559/3212184000:ℚ) (884144262009,894367304176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50279238005497577/100000000000000000:ℚ) (3624038677188,3629666624465)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2214489889589,2230368742604)⟩,⟨powerIntervalFromScaled (288315923839433111/1000000000000000000:ℚ) (1594642059959,1599124207925), powerIntervalFromScaled (281352261457265257/500000000000000000:ℚ) (4279236739403,4284793410484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (343089543322,348617094185), powerIntervalFromScaled (649651937/2141456000:ℚ) (807160756032,816846255659)⟩,⟨powerIntervalFromScaled (429668172533933111/1000000000000000000:ℚ) (2873655489989,2879139157482), powerIntervalFromScaled (337536332380615257/500000000000000000:ℚ) (5598721528822,5603688599565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (884144262009,894367304176), powerIntervalFromScaled (536919011/1284873600:ℚ) (1586397704233,1600300676944)⟩,⟨powerIntervalFromScaled (351322730405433111/1000000000000000000:ℚ) (2134891911852,2139937819823), powerIntervalFromScaled (310483596446265257/500000000000000000:ℚ) (4949142069408,4954466873857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2214489889589,2230368742604), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779)⟩,⟨powerIntervalFromScaled (196575494804560337/500000000000000000:ℚ) (2520533117369,2525849193558), powerIntervalFromScaled (161253747040757311/250000000000000000:ℚ) (5234663412106,5239846080373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (807160756032,816846255659), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (278977753466910337/500000000000000000:ℚ) (4226031171817,4231599694040), powerIntervalFromScaled (196436975379682311/250000000000000000:ℚ) (7005160677827,7008973674689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1586397704233,1600300676944), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (227574574764560337/500000000000000000:ℚ) (3128742345558,3134305234356), powerIntervalFromScaled (176956051674657311/250000000000000000:ℚ) (6004285311044,6008969687397)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020)⟩,⟨powerIntervalFromScaled (124653495960310241/250000000000000000:ℚ) (3579668135728,3585294700674), powerIntervalFromScaled (618072584420169547/1000000000000000000:ℚ) (4915123909248,4920463997874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347)⟩,⟨powerIntervalFromScaled (168312849727135241/250000000000000000:ℚ) (5576438465379,5581419796183), powerIntervalFromScaled (782496295047369547/1000000000000000000:ℚ) (6962409624327,6966264545774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3049234259218,3066446443453)⟩,⟨powerIntervalFromScaled (139500590524485241/250000000000000000:ℚ) (4226555063705,4232123474205), powerIntervalFromScaled (679992335533969547/1000000000000000000:ℚ) (5659056448774,5663984229536)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3917296486794,3934734355190)⟩,⟨powerIntervalFromScaled (10709912335022403/20000000000000000:ℚ) (3977334092196,3982944215297), powerIntervalFromScaled (74356094826945701/125000000000000000:ℚ) (4644950730943,4650399220285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2128421843290,2144086330084)⟩,⟨powerIntervalFromScaled (14291208385234403/20000000000000000:ℚ) (6088827876390,6093447954429), powerIntervalFromScaled (96154948797783201/125000000000000000:ℚ) (6788991427450,6793012276648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3049234259218,3066446443453), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3341857421595,3359262164257)⟩,⟨powerIntervalFromScaled (11860856716888403/20000000000000000:ℚ) (4624148882930,4629604740130), powerIntervalFromScaled (81776344469820701/125000000000000000:ℚ) (5345202886846,5350324063624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3917296486794,3934734355190), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610)⟩,⟨powerIntervalFromScaled (267827212479448771/500000000000000000:ℚ) (3979075426514,3984685339287), powerIntervalFromScaled (296798909563649861/500000000000000000:ℚ) (4630538352206,4635991961491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2128421843290,2144086330084), powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433)⟩,⟨powerIntervalFromScaled (359407693438298771/500000000000000000:ℚ) (6142425811435,6147004195497), powerIntervalFromScaled (386242641738849861/500000000000000000:ℚ) (6831319572728,6835300539708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3341857421595,3359262164257), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3648617800465,3666093977482)⟩,⟨powerIntervalFromScaled (295499798385848771/500000000000000000:ℚ) (4600649811201,4606113819530), powerIntervalFromScaled (325570862823599861/500000000000000000:ℚ) (5308228216765,5313370354398)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4348668943009,4365864952862)⟩,⟨powerIntervalFromScaled (547337768892632831/1000000000000000000:ℚ) (4107855329347,4113446492562), powerIntervalFromScaled (577330139783376111/1000000000000000000:ℚ) (4444436661923,4449950147379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2498551215736,2515027940290)⟩,⟨powerIntervalFromScaled (732421470149832831/1000000000000000000:ℚ) (6314828707784,6319268164894), powerIntervalFromScaled (760383893905076111/1000000000000000000:ℚ) (6673934094909,6678061308500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3648617800465,3666093977482), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3807319816892,3824784276160)⟩,⟨powerIntervalFromScaled (601445836562832831/1000000000000000000:ℚ) (4721195776770,4726616048241), powerIntervalFromScaled (632692739995676111/1000000000000000000:ℚ) (5087715056358,5092973934072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4348668943009,4365864952862), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011)⟩,⟨powerIntervalFromScaled (544735995614062981/1000000000000000000:ℚ) (4079062830754,4084658728578), powerIntervalFromScaled (574338523712981887/1000000000000000000:ℚ) (4410481632351,4416004772075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2498551215736,2515027940290), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936)⟩,⟨powerIntervalFromScaled (731658300521562981/1000000000000000000:ℚ) (6305117880987,6309565356296), powerIntervalFromScaled (759350296440281887/1000000000000000000:ℚ) (6660546510397,6664685904316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3807319816892,3824784276160), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3969580286493,3987000357204)⟩,⟨powerIntervalFromScaled (597515854294762981/1000000000000000000:ℚ) (4675727183755,4681164511355), powerIntervalFromScaled (628473436324681887/1000000000000000000:ℚ) (5037709049046,5042992390794)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4649445746474,4666351849197)⟩,⟨powerIntervalFromScaled (541298227176182227/1000000000000000000:ℚ) (4041119141082,4046720803509), powerIntervalFromScaled (142627375481103617/250000000000000000:ℚ) (4367144758537,4372679639225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2762693842335,2779588279476)⟩,⟨powerIntervalFromScaled (729974584148282227/1000000000000000000:ℚ) (6283710766853,6288175837206), powerIntervalFromScaled (189348809992253617/250000000000000000:ℚ) (6635247532510,6639409831725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3969580286493,3987000357204), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4135406960461,4152749201769)⟩,⟨powerIntervalFromScaled (592658491918982227/1000000000000000000:ℚ) (4619725636477,4625183041941), powerIntervalFromScaled (155831236059253617/250000000000000000:ℚ) (4976906824100,4982218889055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4649445746474,4666351849197), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359)⟩,⟨powerIntervalFromScaled (537026598567820401/1000000000000000000:ℚ) (3994131565781,3999739611463), powerIntervalFromScaled (282922768684280749/500000000000000000:ℚ) (4314544851392,4320093098924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2762693842335,2779588279476), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161)⟩,⟨powerIntervalFromScaled (727372051887620401/1000000000000000000:ℚ) (6250667884527,6255159894826), powerIntervalFromScaled (377260363891230749/500000000000000000:ℚ) (6598106991128,6602302649720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4135406960461,4152749201769), powerIntervalFromScaled (574496653/856582400:ℚ) (4304807456019,4322037669009)⟩,⟨powerIntervalFromScaled (586875610602820401/1000000000000000000:ℚ) (4553338110353,4558817972286), powerIntervalFromScaled (308624707984930749/500000000000000000:ℚ) (4905463659896,4910808023336)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4960821883817,4977330827975)⟩,⟨powerIntervalFromScaled (531923357008967579/1000000000000000000:ℚ) (3938229259926,3943843798420), powerIntervalFromScaled (560349226395355561/1000000000000000000:ℚ) (4252822351513,4258385033376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3040834069807,3058038818134)⟩,⟨powerIntervalFromScaled (723852557993067579/1000000000000000000:ℚ) (6206072348878,6210600294695), powerIntervalFromScaled (750728909447755561/1000000000000000000:ℚ) (6549217256403,6553456340282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4304807456019,4322037669009), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4477789261250,4494872500492)⟩,⟨powerIntervalFromScaled (580169189757267579/1000000000000000000:ℚ) (4476737640965,4482241574412), powerIntervalFromScaled (610249144051855561/1000000000000000000:ℚ) (4823560613969,4828940046928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (771134889431,780556988896), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4960821883817,4977330827975), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732)⟩,⟨powerIntervalFromScaled (16437214738937093/31250000000000000:ℚ) (3873563562608,3879184097401), powerIntervalFromScaled (55402331085079719/100000000000000000:ℚ) (4182139669741,4187717198314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3040834069807,3058038818134), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651)⟩,⟨powerIntervalFromScaled (11240907644595109/15625000000000000:ℚ) (6150030029061,6154602439763), powerIntervalFromScaled (74602209225179719/100000000000000000:ℚ) (6488693414774,6492985484989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4477789261250,4494872500492), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4654359739653,4671260324375)⟩,⟨powerIntervalFromScaled (8945958382526359/15625000000000000:ℚ) (4390123875083,4395652611644), powerIntervalFromScaled (60232657310749719/100000000000000000:ℚ) (4731405060146,4736821409693)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5282833240261,5298834177113)⟩,⟨powerIntervalFromScaled (129807911180365787/250000000000000000:ℚ) (3800308426232,3805933758571), powerIntervalFromScaled (546870692101042411/1000000000000000000:ℚ) (4102681618564,4108273655337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3333042095131,3350442867861)⟩,⟨powerIntervalFromScaled (178517693911665787/250000000000000000:ℚ) (6082669781656,6087294604051), powerIntervalFromScaled (740402754618542411/1000000000000000000:ℚ) (6416673519166,6421027515816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4654359739653,4671260324375), powerIntervalFromScaled (12139584997/17131648000:ℚ) (4834526134468,4851207659358)⟩,⟨powerIntervalFromScaled (140998574124240787/250000000000000000:ℚ) (4293723745251,4299277013790), powerIntervalFromScaled (593484313607742411/1000000000000000000:ℚ) (4629231342552,4634685412760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (609828165781,617966296425), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5282833240261,5298834177113), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928)⟩,⟨powerIntervalFromScaled (20465932981025967/40000000000000000:ℚ) (3718660948885,3724289082518), powerIntervalFromScaled (134723611852637333/250000000000000000:ℚ) (4014655942647,4020261303447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3333042095131,3350442867861), powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146)⟩,⟨powerIntervalFromScaled (28312516112153967/40000000000000000:ℚ) (6004143762710,6008828245199), powerIntervalFromScaled (183468390480887333/250000000000000000:ℚ) (6333318918463,6337743045224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/17131648000:ℚ) (4834526134468,4851207659358), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434)⟩,⟨powerIntervalFromScaled (22181218675001967/40000000000000000:ℚ) (4187792280916,4193368688942), powerIntervalFromScaled (145931289497462333/250000000000000000:ℚ) (4517301558881,4522792992582)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5785867475236,5800890901417)⟩,⟨powerIntervalFromScaled (243121981031435161/500000000000000000:ℚ) (3449349367560,3454966971158), powerIntervalFromScaled (537252055070589007/1000000000000000000:ℚ) (3996607135381,4002214865756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146), powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043)⟩,⟨powerIntervalFromScaled (342399315950135161/500000000000000000:ℚ) (5718202031408,5723090342672), powerIntervalFromScaled (733591591096389007/1000000000000000000:ℚ) (6329727078663,6334154189902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434), powerIntervalFromScaled (6394618467/8565824000:ℚ) (5396671530475,5412470353437)⟩,⟨powerIntervalFromScaled (262543008430435161/500000000000000000:ℚ) (3863730794599,3869352097293), powerIntervalFromScaled (580206305542789007/1000000000000000000:ℚ) (4477160421177,4482664227233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5785867475236,5800890901417), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6134617745205,6148840858144)⟩,⟨powerIntervalFromScaled (466452614100063607/1000000000000000000:ℚ) (3244119413811,3249707524485), powerIntervalFromScaled (516125396778869033/1000000000000000000:ℚ) (3766795178283,3772421988227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3797878156429,3815344203043), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847)⟩,⟨powerIntervalFromScaled (667047380929763607/1000000000000000000:ℚ) (5500748266906,5505777016555), powerIntervalFromScaled (714924328659569033/1000000000000000000:ℚ) (6093405953091,6098022497895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/8565824000:ℚ) (5396671530475,5412470353437), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5789542449011,5804557949849)⟩,⟨powerIntervalFromScaled (500880904929563607/1000000000000000000:ℚ) (3603718773916,3609346191844), powerIntervalFromScaled (555044991254969033/1000000000000000000:ℚ) (4193529533820,4199104792594)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6134617745205,6148840858144), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846)⟩,⟨powerIntervalFromScaled (406489251071833071/1000000000000000000:ℚ) (2647780347571,2653165021102), powerIntervalFromScaled (100042149666671027/200000000000000000:ℚ) (3596603416686,3602230607895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394)⟩,⟨powerIntervalFromScaled (610103954717033071/1000000000000000000:ℚ) (4821866615269,4827246751261), powerIntervalFromScaled (140223596041191027/200000000000000000:ℚ) (5920498801018,5925245106484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5789542449011,5804557949849), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6618980467603,6631937592444)⟩,⟨powerIntervalFromScaled (430961697112033071/1000000000000000000:ℚ) (2886435453800,2891923889799), powerIntervalFromScaled (106943655590551027/200000000000000000:ℚ) (3968814109176,3974425244560)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (220624441074462769/500000000000000000:ℚ) (2988720765872,2994244280602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (322654021322562769/500000000000000000:ℚ) (5238174621230,5243355390716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6618980467603,6631937592444), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (232895976619962769/500000000000000000:ℚ) (3237338881941,3242925686122)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870)⟩,⟨powerIntervalFromScaled (103845053613/1000000000000:ℚ) (353181630899,354991500254), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826), powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59935418356662333/250000000000000000:ℚ) (1214460264321,1218381009742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12505766816904,12519089858097)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247725129040267169/1000000000000000000:ℚ) (1274630713907,1278651180224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15362812194740,15394255038682)⟩,⟨powerIntervalFromScaled (10930410485232831/1000000000000000000:ℚ) (12724884219,12855243210), powerIntervalFromScaled (87805818826212333/250000000000000000:ℚ) (2133999819475,2139044985734)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919)⟩,⟨powerIntervalFromScaled (8700528941285241/250000000000000000:ℚ) (70328628150,70863645385), powerIntervalFromScaled (193913689299299861/500000000000000000:ℚ) (2470313202245,2475599527820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12505766816904,12519089858097), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (117075527688999861/500000000000000000:ℚ) (1172887010406,1176736202124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15362812194740,15394255038682), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (36387056479310241/250000000000000000:ℚ) (581351478176,583885552836), powerIntervalFromScaled (274693002183299861/500000000000000000:ℚ) (4130568017334,4136155227940)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850)⟩,⟨powerIntervalFromScaled (23670547782758131/125000000000000000:ℚ) (857343040150,860568884484), powerIntervalFromScaled (97679659126732311/250000000000000000:ℚ) (2497547236493,2502849887513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (649651937/513949440:ℚ) (16356738669045,16395109380896)⟩,⟨powerIntervalFromScaled (4593473579445631/125000000000000000:ℚ) (76209300657,76779627558), powerIntervalFromScaled (62648728802882311/250000000000000000:ℚ) (1296488193523,1300543796288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (1041916289/755808000:ℚ) (19623877346884,19686977013585)⟩,⟨powerIntervalFromScaled (43717081560195631/125000000000000000:ℚ) (2120679456355,2125713479653), powerIntervalFromScaled (144945419620107311/250000000000000000:ℚ) (4472324328808,4477829588422)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821)⟩,⟨powerIntervalFromScaled (13486421090134309/50000000000000000:ℚ) (1445238196078,1449518394270), powerIntervalFromScaled (189800302704075019/500000000000000000:ℚ) (2393350865311,2398588555848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16356738669045,16395109380896), powerIntervalFromScaled (649651937/503872000:ℚ) (17051283521786,17094668400883)⟩,⟨powerIntervalFromScaled (6531129326239309/50000000000000000:ℚ) (495535305998,497816854498), powerIntervalFromScaled (123425652157175019/500000000000000000:ℚ) (1267999150582,1272008843457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19623877346884,19686977013585), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20387245833230,20456517217621)⟩,⟨powerIntervalFromScaled (22866822715434309/50000000000000000:ℚ) (3150963365571,3156531610551), powerIntervalFromScaled (291518092994075019/500000000000000000:ℚ) (4509433047903,4514926949957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519)⟩,⟨powerIntervalFromScaled (144460241481560337/500000000000000000:ℚ) (1599580530344,1604068976201), powerIntervalFromScaled (201423606055343767/500000000000000000:ℚ) (2612834871632,2618201657731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17051283521786,17094668400883), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959)⟩,⟨powerIntervalFromScaled (78579639582810337/500000000000000000:ℚ) (651095664542,653820487293), powerIntervalFromScaled (138936409977343767/500000000000000000:ℚ) (1510117926183,1514488591345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20387245833230,20456517217621), powerIntervalFromScaled (122414859/85658240:ℚ) (21165887270483,21241595219020)⟩,⟨powerIntervalFromScaled (245377755155010337/500000000000000000:ℚ) (3496698036978,3502319752514), powerIntervalFromScaled (310535147880393767/500000000000000000:ℚ) (4950355155376,4955679408179)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750)⟩,⟨powerIntervalFromScaled (153402718814778021/500000000000000000:ℚ) (1747882061130,1752549068748), powerIntervalFromScaled (212399595184215257/500000000000000000:ℚ) (2825714564103,2831179565871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18485833287757,18539998477478)⟩,⟨powerIntervalFromScaled (91391629917778021/500000000000000000:ℚ) (813724833447,816851765127), powerIntervalFromScaled (154000733420615257/500000000000000000:ℚ) (1757949891715,1762628304101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21165887270483,21241595219020), powerIntervalFromScaled (37374109637/25697472000:ℚ) (21959828943813,22042241554640)⟩,⟨powerIntervalFromScaled (261637397642328021/500000000000000000:ℚ) (3844073065367,3849695788474), powerIntervalFromScaled (329112887278715257/500000000000000000:ℚ) (5393699338409,5398792430644)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750), powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014)⟩,⟨powerIntervalFromScaled (69514141402715289/200000000000000000:ℚ) (2101320486453,2106338086830), powerIntervalFromScaled (82459957812107513/200000000000000000:ℚ) (2703841698774,2709253598427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18485833287757,18539998477478), powerIntervalFromScaled (69512757259/51394944000:ℚ) (18853962900368,18910982352449)⟩,⟨powerIntervalFromScaled (46336617386695289/200000000000000000:ℚ) (1154683766417,1158500921873), powerIntervalFromScaled (59948289880807513/200000000000000000:ℚ) (1688801530845,1693399806718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (21959828943813,22042241554640), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22362545777367,22448412259667)⟩,⟨powerIntervalFromScaled (115816530507815289/200000000000000000:ℚ) (4464366771392,4469874405366), powerIntervalFromScaled (130696888025167513/200000000000000000:ℚ) (5336444997222,5341571174249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809)⟩,⟨powerIntervalFromScaled (177985113382688767/500000000000000000:ℚ) (2176712842782,2181792885891), powerIntervalFromScaled (421842932997268239/1000000000000000000:ℚ) (2796733910847,2802187027079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (18853962900368,18910982352449), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099)⟩,⟨powerIntervalFromScaled (122149279259638767/500000000000000000:ℚ) (1248690099815,1252668120307), powerIntervalFromScaled (313624881426268239/1000000000000000000:ℚ) (1805535330793,1810266461743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22362545777367,22448412259667), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22769097707346,22858486284250)⟩,⟨powerIntervalFromScaled (297578423109588767/500000000000000000:ℚ) (4648502500027,4653949717112), powerIntervalFromScaled (670890029041368239/1000000000000000000:ℚ) (5547589980212,5552589570472)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069)⟩,⟨powerIntervalFromScaled (364038267387667093/1000000000000000000:ℚ) (2249932235850,2255069095641), powerIntervalFromScaled (431055062527116347/1000000000000000000:ℚ) (2887358607489,2892847384582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19601637830983,19664559805083)⟩,⟨powerIntervalFromScaled (256681849208467093/1000000000000000000:ℚ) (1343243535410,1347372415945), powerIntervalFromScaled (327278354628516347/1000000000000000000:ℚ) (1922761923325,1927614838969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22769097707346,22858486284250), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23179488025484,23272467313868)⟩,⟨powerIntervalFromScaled (611001963144567093/1000000000000000000:ℚ) (4832347218913,4837722990730), powerIntervalFromScaled (688069105507016347/1000000000000000000:ℚ) (5758561255109,5763422096452)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069), powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918)⟩,⟨powerIntervalFromScaled (371773669241079063/1000000000000000000:ℚ) (2320862454675,2326050876641), powerIntervalFromScaled (219967428863778977/500000000000000000:ℚ) (2975591532828,2981110848299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19601637830983,19664559805083), powerIntervalFromScaled (7146171307/5139494400:ℚ) (19981190200352,20047161271546)⟩,⟨powerIntervalFromScaled (268831934729479063/1000000000000000000:ℚ) (1438152946774,1442422998891), powerIntervalFromScaled (170350349445178977/500000000000000000:ℚ) (2040297569833,2045261604326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23179488025484,23272467313868), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23593719998302,23690359006084)⟩,⟨powerIntervalFromScaled (626616954179579063/1000000000000000000:ℚ) (5015757073174,5021050915180), powerIntervalFromScaled (352510236172078977/500000000000000000:ℚ) (5969209711135,5973920231715)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914)⟩,⟨powerIntervalFromScaled (379175298467217981/1000000000000000000:ℚ) (2389393478957,2394628567372), powerIntervalFromScaled (56060128540560229/125000000000000000:ℚ) (3061314313092,3066859464506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (19981190200352,20047161271546), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20364557158214,20433643103692)⟩,⟨powerIntervalFromScaled (280747815171817981/1000000000000000000:ℚ) (1533239156613,1537641020429), powerIntervalFromScaled (44236346525285229/125000000000000000:ℚ) (2157968327564,2163033224452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23593719998302,23690359006084), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24011796867514,24112164990989)⟩,⟨powerIntervalFromScaled (642000794966817981/1000000000000000000:ℚ) (5198593210902,5203795176299), powerIntervalFromScaled (90217870116497729/125000000000000000:ℚ) (6179391047149,6183940259188)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283)⟩,⟨powerIntervalFromScaled (386242045893233111/1000000000000000000:ℚ) (2455421197033,2460698401674), powerIntervalFromScaled (456692312413445817/1000000000000000000:ℚ) (3144414202880,3149980894223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20364557158214,20433643103692), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325)⟩,⟨powerIntervalFromScaled (292428513921233111/1000000000000000000:ℚ) (1628333628725,1632858281345), powerIntervalFromScaled (366847459417645817/1000000000000000000:ℚ) (2275609122411,2280765037321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24011796867514,24112164990989), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24433721850419,24537888871639)⟩,⟨powerIntervalFromScaled (657152484851233111/1000000000000000000:ℚ) (5380721495154,5385822168464), powerIntervalFromScaled (738235429949045817/1000000000000000000:ℚ) (6388965508575,6393343001856)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21813821302461,21894990416583)⟩,⟨powerIntervalFromScaled (406687117446255781/1000000000000000000:ℚ) (2649683167144,2655068794328), powerIntervalFromScaled (44724238340467577/100000000000000000:ℚ) (3048841418498,3054383041391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325), powerIntervalFromScaled (1948955811/1370531840:ℚ) (20946767495856,21020649983371)⟩,⟨powerIntervalFromScaled (317587368100755781/1000000000000000000:ℚ) (1839311261319,1844078643877), powerIntervalFromScaled (35980834008347577/100000000000000000:ℚ) (2211447182777,2216554641170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24433721850419,24537888871639), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24646128383333,24752221141536)⟩,⟨powerIntervalFromScaled (685785337311455781/1000000000000000000:ℚ) (5730368805613,5735248881420), powerIntervalFromScaled (73296545589997577/100000000000000000:ℚ) (6321753507449,6326187232838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21813821302461,21894990416583), powerIntervalFromScaled (149579984927/102789888000:ℚ) (21985608682047,22068241335156)⟩,⟨powerIntervalFromScaled (410080991073977361/1000000000000000000:ℚ) (2682389541993,2687791235463), powerIntervalFromScaled (90196338263617591/200000000000000000:ℚ) (3086545462336,3092097514237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (20946767495856,21020649983371), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21142748626501,21218263293383)⟩,⟨powerIntervalFromScaled (323375610413477361/1000000000000000000:ℚ) (1889011182713,1893830186853), powerIntervalFromScaled (73196777428157591/200000000000000000:ℚ) (2267705800760,2272855897976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24646128383333,24752221141536), powerIntervalFromScaled (26431927611/17131648000:ℚ) (24859498140290,24967534224479)⟩,⟨powerIntervalFromScaled (693311699161177361/1000000000000000000:ℚ) (5823448096287,5828263868724), powerIntervalFromScaled (148182196050077591/200000000000000000:ℚ) (6423176490571,6427524946135)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (21985608682047,22068241335156), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22158102054192,22242210747166)⟩,⟨powerIntervalFromScaled (413390633283292759/1000000000000000000:ℚ) (2714408575763,2719825406938), powerIntervalFromScaled (454636488222404847/1000000000000000000:ℚ) (3123541517502,3129103117897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21142748626501,21218263293383), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21339685974198,21416849570865)⟩,⟨powerIntervalFromScaled (329104627728692759/1000000000000000000:ℚ) (1938621530217,1943490066918), powerIntervalFromScaled (372100370592304847/1000000000000000000:ℚ) (2323873761086,2329064297982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (24859498140290,24967534224479), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25073831516757,25183828563434)⟩,⟨powerIntervalFromScaled (700779579107592759/1000000000000000000:ℚ) (5916280948014,5921030323344), powerIntervalFromScaled (748798269849204847/1000000000000000000:ℚ) (6524369696653,6528630637459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22158102054192,22242210747166), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797)⟩,⟨powerIntervalFromScaled (416615913195582837/1000000000000000000:ℚ) (2745729120773,2751160200437), powerIntervalFromScaled (91641325405117931/200000000000000000:ℚ) (3159817620679,3165387933038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21339685974198,21416849570865), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457)⟩,⟨powerIntervalFromScaled (334774305196182837/1000000000000000000:ℚ) (1988124612575,1993040637972), powerIntervalFromScaled (75631532238317931/200000000000000000:ℚ) (2379933170269,2385161997527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25073831516757,25183828563434), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25289128906744,25401104599755)⟩,⟨powerIntervalFromScaled (708188859452082837/1000000000000000000:ℚ) (6008852101335,6013533050679), powerIntervalFromScaled (151325438464277931/200000000000000000:ℚ) (6625317281391,6629488531062)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22505207826418,22592306227265)⟩,⟨powerIntervalFromScaled (104939175316765117/250000000000000000:ℚ) (2776340344124,2781784821505), powerIntervalFromScaled (115422990533678119/250000000000000000:ℚ) (3195362117853,3200940348704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457), powerIntervalFromScaled (148770293573/102789888000:ℚ) (21736431008141,21816942916950)⟩,⟨powerIntervalFromScaled (85096132305065117/250000000000000000:ℚ) (2037503179253,2042464694586), powerIntervalFromScaled (96038907775803119/250000000000000000:ℚ) (2435866547021,2441131565025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25289128906744,25401104599755), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25505390702819,25619362773194)⟩,⟨powerIntervalFromScaled (178884855943340117/250000000000000000:ℚ) (6101146535784,6105757094665), powerIntervalFromScaled (191099404181903119/250000000000000000:ℚ) (6726003636873,6730083087139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22505207826418,22592306227265), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22679820749441,22768432880821)⟩,⟨powerIntervalFromScaled (422812869262144283/1000000000000000000:ℚ) (2806231722661,2811688784500), powerIntervalFromScaled (232546174712957717/500000000000000000:ℚ) (3230163659451,3235749057440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (21736431008141,21816942916950), powerIntervalFromScaled (14941994551/10278988800:ℚ) (21936239533921,22018450925299)⟩,⟨powerIntervalFromScaled (345935187434444283/1000000000000000000:ℚ) (2086740402401,2091745453932), powerIntervalFromScaled (195047076936857717/500000000000000000:ℚ) (2491656806458,2496955965133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25505390702819,25619362773194), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25722617296114,25838603521919)⟩,⟨powerIntervalFromScaled (722831156902244283/1000000000000000000:ℚ) (6193149464225,6197687732103), powerIntervalFromScaled (386054706767857717/500000000000000000:ℚ) (6826413386111,6830398996347)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22679820749441,22768432880821), powerIntervalFromScaled (304736940169/205579776000:ℚ) (22855140710920,22945279198757)⟩,⟨powerIntervalFromScaled (212892145114341747/500000000000000000:ℚ) (2835393038230,2840861907840), powerIntervalFromScaled (7318869472113151/15625000000000000:ℚ) (3264211195735,3269803050682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (21936239533921,22018450925299), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22137005955847,22220933780642)⟩,⟨powerIntervalFromScaled (175713084338341747/500000000000000000:ℚ) (2135819860059,2140866538950), powerIntervalFromScaled (12374159512616927/31250000000000000:ℚ) (2547287245330,2552618543958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25722617296114,25838603521919), powerIntervalFromScaled (161839825351/102789888000:ℚ) (25940809076343,26058827282520)⟩,⟨powerIntervalFromScaled (365031972447991747/500000000000000000:ℚ) (6284846327408,6289310467210), powerIntervalFromScaled (24367576705985677/31250000000000000:ℚ) (6926531377789,6930421174554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (22855140710920,22945279198757), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416)⟩,⟨powerIntervalFromScaled (4286708384722721/10000000000000000:ℚ) (2863814373191,2869294309511), powerIntervalFromScaled (471637711231555831/1000000000000000000:ℚ) (3297493972462,3303091614407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22137005955847,22220933780642), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311)⟩,⟨powerIntervalFromScaled (3568573629649721/10000000000000000:ℚ) (2184725520488,2189811962643), powerIntervalFromScaled (401792358921055831/1000000000000000000:ℚ) (2602741528194,2608103015199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (25940809076343,26058827282520), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26159966431805,26280034490025)⟩,⟨powerIntervalFromScaled (7372376750145721/10000000000000000:ℚ) (6376222788784,6380611026430), powerIntervalFromScaled (787356613092455831/1000000000000000000:ℚ) (7026342681258,7030134757829)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23207902785641,23301131988197)⟩,⟨powerIntervalFromScaled (107868097383138119/250000000000000000:ℚ) (2891486106199,2896976402836), powerIntervalFromScaled (237391202294313171/500000000000000000:ℚ) (3330001526769,3335604325013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22541414149183,22628825891851)⟩,⟨powerIntervalFromScaled (90557165368588119/250000000000000000:ℚ) (2233441727536,2238566113421), powerIntervalFromScaled (203775897477013171/500000000000000000:ℚ) (2658003674454,2663393447168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26159966431805,26280034490025), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26380089749401,26502225577911)⟩,⟨powerIntervalFromScaled (186088058924088119/250000000000000000:ℚ) (6467264729525,6471575353454), powerIntervalFromScaled (397445881780013171/500000000000000000:ℚ) (7125832581718,7129525097620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23207902785641,23301131988197), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23385345414955,23480139037559)⟩,⟨powerIntervalFromScaled (434188820160033883/1000000000000000000:ℚ) (2918398908225,2923898892494), powerIntervalFromScaled (477841587759024631/1000000000000000000:ℚ) (3361723683289,3367331045425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22541414149183,22628825891851), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028)⟩,⟨powerIntervalFromScaled (367539956514233883/1000000000000000000:ℚ) (2281953186954,2287113741384), powerIntervalFromScaled (413251291305924631/1000000000000000000:ℚ) (2713058046194,2718474250594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26380089749401,26502225577911), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26601179414642,26725400978114)⟩,⟨powerIntervalFromScaled (751407516536033883/1000000000000000000:ℚ) (6557958243774,6562189604459), powerIntervalFromScaled (802367781814524631/1000000000000000000:ℚ) (7224986575625,7228577756154)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23385345414955,23480139037559), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23563496114880,23659866907032)⟩,⟨powerIntervalFromScaled (218410004146555489/500000000000000000:ℚ) (2944543738809,2950052770761), powerIntervalFromScaled (19232604941944467/40000000000000000:ℚ) (3392650550484,3398261921422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028), powerIntervalFromScaled (30533641039/20557977600:ℚ) (22949658894152,23040622951853)⟩,⟨powerIntervalFromScaled (186395570753155489/500000000000000000:ℚ) (2330244953572,2335439945478), powerIntervalFromScaled (16755629121228467/40000000000000000:ℚ) (2767889336753,2773330167182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26601179414642,26725400978114), powerIntervalFromScaled (54812811033/34263296000:ℚ) (26823235811660,26949561121043)⟩,⟨powerIntervalFromScaled (379201704130905489/500000000000000000:ℚ) (6648289634077,6652440143543), powerIntervalFromScaled (32391381797988467/40000000000000000:ℚ) (7323790366265,7327278502012)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23563496114880,23659866907032), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219)⟩,⟨powerIntervalFromScaled (109841458258921119/250000000000000000:ℚ) (2969911842524,2975429313972), powerIntervalFromScaled (483702876071364969/1000000000000000000:ℚ) (3422772517179,3428387378166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (22949658894152,23040622951853), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585)⟩,⟨powerIntervalFromScaled (94495527740721119/250000000000000000:ℚ) (2378302419288,2383530161452), powerIntervalFromScaled (424469986407964969/1000000000000000000:ℚ) (2822482559966,2827946258834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (26823235811660,26949561121043), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27046259323217,27174706435590)⟩,⟨powerIntervalFromScaled (191334950678421119/250000000000000000:ℚ) (6738245407009,6742313538345), powerIntervalFromScaled (817141931308464969/1000000000000000000:ℚ) (7422229859519,7425613305889)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219), powerIntervalFromScaled (311429304547/205579776000:ℚ) (23921922749477,24021486251805)⟩,⟨powerIntervalFromScaled (88365234927154239/200000000000000000:ℚ) (2994494745666,3000020079201), powerIntervalFromScaled (15203272210163869/31250000000000000:ℚ) (3452080249293,3457698116925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23361743471317,23456328633756)⟩,⟨powerIntervalFromScaled (76622552093294239/200000000000000000:ℚ) (2426111301779,2431370150560), powerIntervalFromScaled (1679644331720093/3906250000000000:ℚ) (2876823040048,2882307897516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27046259323217,27174706435590), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27270250330718,27400837349141)⟩,⟨powerIntervalFromScaled (154443318564474239/200000000000000000:ℚ) (6827812268979,6831796555849), powerIntervalFromScaled (25763744389338869/31250000000000000:ℚ) (7520291159796,7523568336521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (23921922749477,24021486251805), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24102199193538,24203378297564)⟩,⟨powerIntervalFromScaled (111050228616325871/250000000000000000:ℚ) (3018284253141,3023816901142), powerIntervalFromScaled (489220494168756721/1000000000000000000:ℚ) (3480564686760,3486185111988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23361743471317,23456328633756), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176)⟩,⟨powerIntervalFromScaled (97045746662325871/250000000000000000:ℚ) (2473657633904,2478945988935), powerIntervalFromScaled (435447499229956721/1000000000000000000:ℚ) (2930896402046,2936400755692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27270250330718,27400837349141), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27495209214218,27627954287587)⟩,⟨powerIntervalFromScaled (194758418147350871/250000000000000000:ℚ) (6916977122219,6920876158365), powerIntervalFromScaled (831678093171056721/1000000000000000000:ℚ) (7617960566126,7621129956780)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24102199193538,24203378297564), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24283184726999,24385992304362)⟩,⟨powerIntervalFromScaled (223244967499257941/500000000000000000:ℚ) (3041272445526,3046811889170), powerIntervalFromScaled (1967400377190771/4000000000000000:ℚ) (3508217040621,3513839607750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176), powerIntervalFromScaled (155266812943/102789888000:ℚ) (23777671136205,23875946582951)⟩,⟨powerIntervalFromScaled (196596343586957941/500000000000000000:ℚ) (2520927753726,2526244057598), powerIntervalFromScaled (1763382088626371/4000000000000000:ℚ) (2984688562836,2990210797308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27495209214218,27627954287587), powerIntervalFromScaled (167037040847/102789888000:ℚ) (27721136352434,27856057675339)⟩,⟨powerIntervalFromScaled (392895468533257941/500000000000000000:ℚ) (7005727060904,7009539499654), powerIntervalFromScaled (3355426525581571/4000000000000000:ℚ) (7715224568410,7718284719918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24283184726999,24385992304362), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165)⟩,⟨powerIntervalFromScaled (448693119792708391/1000000000000000000:ℚ) (3063451676340,3068997424595), powerIntervalFromScaled (15449793131973191/31250000000000000:ℚ) (3535028790296,3540653115982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (23777671136205,23875946582951), powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497)⟩,⟨powerIntervalFromScaled (398141760713308391/1000000000000000000:ℚ) (2567908295116,2573251033044), powerIntervalFromScaled (13943215739260691/31250000000000000:ℚ) (3038185722627,3043724269280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (27721136352434,27856057675339), powerIntervalFromScaled (10480418299/6424368000:ℚ) (27948032122757,28085147935333)⟩,⟨powerIntervalFromScaled (792488282336208391/1000000000000000000:ℚ) (7094049367448,7097773921212), powerIntervalFromScaled (26436728694998191/31250000000000000:ℚ) (7812069843813,7815019365957)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165), powerIntervalFromScaled (315890880799/205579776000:ℚ) (24647284071918,24753387332046)⟩,⟨powerIntervalFromScaled (112702588367350321/250000000000000000:ℚ) (3084814569476,3090366158100), powerIntervalFromScaled (496850222249416861/1000000000000000000:ℚ) (3560991681010,3566617413247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24197445119714,24299480417551)⟩,⟨powerIntervalFromScaled (100757526733400321/250000000000000000:ℚ) (2614586178909,2619953878381), powerIntervalFromScaled (451459530799916861/1000000000000000000:ℚ) (3091374356917,3096927693438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (27948032122757,28085147935333), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28175896901255,28315225489044)⟩,⟨powerIntervalFromScaled (199781401373500321/250000000000000000:ℚ) (7181931508948,7185566948723), powerIntervalFromScaled (853034037949216861/1000000000000000000:ℚ) (7908483253287,7911320818214)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (24647284071918,24753387332046), powerIntervalFromScaled (158503137431/102789888000:ℚ) (24830398386263,24938168916188)⟩,⟨powerIntervalFromScaled (452841521694511147/1000000000000000000:ℚ) (3105354016805,3110911007332), powerIntervalFromScaled (124805122963287579/250000000000000000:ℚ) (3586097721388,3591724538492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24197445119714,24299480417551), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185)⟩,⟨powerIntervalFromScaled (407857626474111147/1000000000000000000:ℚ) (2660948604529,2666339834944), powerIntervalFromScaled (114168822938212579/250000000000000000:ℚ) (3144241208894,3149807858916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28175896901255,28315225489044), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28404731062690,28546290756496)⟩,⟨powerIntervalFromScaled (805702804628211147/1000000000000000000:ℚ) (7269361133736,7272906288600), powerIntervalFromScaled (215008168970987579/250000000000000000:ℚ) (8004451838249,8007176179970)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (24830398386263,24938168916188), powerIntervalFromScaled (12724866757/8223191040:ℚ) (25014222795791,25123673587893)⟩,⟨powerIntervalFromScaled (227393255580623073/500000000000000000:ℚ) (3125063175947,3130625154672), powerIntervalFromScaled (250752030831329091/500000000000000000:ℚ) (3610339181192,3615966790777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24621068628497,24726933728819)⟩,⟨powerIntervalFromScaled (206312110465823073/500000000000000000:ℚ) (2706983042120,2712396414412), powerIntervalFromScaled (230915037877629091/500000000000000000:ℚ) (3196773282240,3202351814943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28404731062690,28546290756496), powerIntervalFromScaled (33927129719/20557977600:ℚ) (28634534980523,28778344156274)⟩,⟨powerIntervalFromScaled (406109889401973073/500000000000000000:ℚ) (7356326068109,7359779824715), powerIntervalFromScaled (433485559250379091/500000000000000000:ℚ) (8099962817361,8102572731252)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (12724866757/8223191040:ℚ) (25014222795791,25123673587893), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25198757549956,25309901626587)⟩,⟨powerIntervalFromScaled (456645209571009759/1000000000000000000:ℚ) (3143935468191,3149502045148), powerIntervalFromScaled (15740650169934831/31250000000000000:ℚ) (3633708589208,3639336727163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24621068628497,24726933728819), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238)⟩,⟨powerIntervalFromScaled (417329792841609759/1000000000000000000:ℚ) (2752677225070,2758111391319), powerIntervalFromScaled (7295683954734603/15625000000000000:ℚ) (3248957834311,3254546864014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (28634534980523,28778344156274), powerIntervalFromScaled (14190441711/8565824000:ℚ) (28865309026927,29011386105533)⟩,⟨powerIntervalFromScaled (818676428044209759/1000000000000000000:ℚ) (7442814313135,7446175615206), powerIntervalFromScaled (27307789166641081/31250000000000000:ℚ) (8195003583444,8197497925746)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25198757549956,25309901626587), powerIntervalFromScaled (320352457051/205579776000:ℚ) (25384002897427,25496853310824)⟩,⟨powerIntervalFromScaled (458417505617072657/1000000000000000000:ℚ) (3161964576581,3167535384514), powerIntervalFromScaled (505810598050653687/1000000000000000000:ℚ) (3656198731272,3661827160725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25048544845345,25158310081595)⟩,⟨powerIntervalFromScaled (421974245662472657/1000000000000000000:ℚ) (2798019142966,2803472795996), powerIntervalFromScaled (471956275127753687/1000000000000000000:ℚ) (3300782369663,3306380555406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (28865309026927,29011386105533), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29097053572793,29245417020007)⟩,⟨powerIntervalFromScaled (825072653314172657/1000000000000000000:ℚ) (7528814041622,7532081889443), powerIntervalFromScaled (880666968968953687/1000000000000000000:ℚ) (8289561700494,8291939387808)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (320352457051/205579776000:ℚ) (25384002897427,25496853310824), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25569959086092,25684528918295)⟩,⟨powerIntervalFromScaled (230051644483452063/500000000000000000:ℚ) (3179144444132,3184719137467), powerIntervalFromScaled (126958328866468337/250000000000000000:ℚ) (3677802648436,3683431158720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25048544845345,25158310081595), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434)⟩,⟨powerIntervalFromScaled (213278741879352063/500000000000000000:ℚ) (2842997034910,2848468907879), powerIntervalFromScaled (119231868544943337/250000000000000000:ℚ) (3352234633924,3357840679039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29097053572793,29245417020007), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29329768987741,29480437314023)⟩,⟨powerIntervalFromScaled (415704178251752063/500000000000000000:ℚ) (7614313595166,7617487045069), powerIntervalFromScaled (221856038759668337/250000000000000000:ℚ) (8383624900825,8385884909607)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25569959086092,25684528918295), powerIntervalFromScaled (322583245177/205579776000:ℚ) (25756626363062,25872928725829)⟩,⟨powerIntervalFromScaled (230851225123110281/500000000000000000:ℚ) (3195469272205,3201047526010), powerIntervalFromScaled (509768834722426159/1000000000000000000:ℚ) (3698513635258,3704142040864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25479876929560,25593613014696)⟩,⟨powerIntervalFromScaled (215539706192660281/500000000000000000:ℚ) (2887599383188,2893088249171), powerIntervalFromScaled (481837263609126159/1000000000000000000:ℚ) (3403302607961,3408915259636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29329768987741,29480437314023), powerIntervalFromScaled (57411418781/34263296000:ℚ) (29563455640128,29716447400506)⟩,⟨powerIntervalFromScaled (418841720205560281/500000000000000000:ℚ) (7699301481329,7702379645186), powerIntervalFromScaled (894120702190126159/1000000000000000000:ℚ) (8477181082293,8479322448345)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (322583245177/205579776000:ℚ) (25756626363062,25872928725829), powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405)⟩,⟨powerIntervalFromScaled (463214881022244583/1000000000000000000:ℚ) (3210933519001,3216515027950), powerIntervalFromScaled (511617033916176367/1000000000000000000:ℚ) (3718325238230,3723953377765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25479876929560,25593613014696), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733)⟩,⟨powerIntervalFromScaled (435539937672044583/1000000000000000000:ℚ) (2931814907275,2937319578830), powerIntervalFromScaled (486685537748976367/1000000000000000000:ℚ) (3453974502346,3459592551184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (29563455640128,29716447400506), powerIntervalFromScaled (4322097707/2569747200:ℚ) (29798113897059,29953447690995)⟩,⟨powerIntervalFromScaled (843897808728844583/1000000000000000000:ℚ) (7783766370908,7786748415616), powerIntervalFromScaled (900756502075176367/1000000000000000000:ℚ) (8570218305647,8572240123609)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405), powerIntervalFromScaled (324814033303/205579776000:ℚ) (26132095166522,26251902044151)⟩,⟨powerIntervalFromScaled (464640473788917369/1000000000000000000:ℚ) (3225531898217,3231116375538), powerIntervalFromScaled (51337779218095469/100000000000000000:ℚ) (3737231254317,3742858989450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733), powerIntervalFromScaled (53921110771/34263296000:ℚ) (25915068017316,26032846041322)⟩,⟨powerIntervalFromScaled (439938966608617369/1000000000000000000:ℚ) (2975632558138,2981151886869), powerIntervalFromScaled (49147219189805469/100000000000000000:ℚ) (3504238752090,3509861031653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (29798113897059,29953447690995), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30033744124395,30191438595649)⟩,⟨powerIntervalFromScaled (850051366026717369/1000000000000000000:ℚ) (7867697095319,7870582242282), powerIntervalFromScaled (90733144733075469/100000000000000000:ℚ) (8662724791944,8664626214787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (324814033303/205579776000:ℚ) (26132095166522,26251902044151), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26320897183404,26442476104355)⟩,⟨powerIntervalFromScaled (232989560975129963/500000000000000000:ℚ) (3239259377797,3244846554227), powerIntervalFromScaled (25752549483620233/50000000000000000:ℚ) (3755225729629,3760852944035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (25915068017316,26032846041322), powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674)⟩,⟨powerIntervalFromScaled (222138203514829963/500000000000000000:ℚ) (3019041512831,3024574388943), powerIntervalFromScaled (24809856115215233/50000000000000000:ℚ) (3554084011633,3559709397988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30033744124395,30191438595649), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30270346686762,30430420523255)⟩,⟨powerIntervalFromScaled (428072008868779963/500000000000000000:ℚ) (7951082644051,7953870168668), powerIntervalFromScaled (45692271578120233/50000000000000000:ℚ) (8754688920080,8756469158587)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26320897183404,26442476104355), powerIntervalFromScaled (327044821429/205579776000:ℚ) (26510411269386,26633775463465)⟩,⟨powerIntervalFromScaled (467230719807074809/1000000000000000000:ℚ) (3252111178847,3257700801578), powerIntervalFromScaled (51663650755027789/100000000000000000:ℚ) (3772302958195,3777929556493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26354121222015,26476012649447)⟩,⟨powerIntervalFromScaled (448552167600674809/1000000000000000000:ℚ) (3062031169363,3067576521207), powerIntervalFromScaled (50086022614847789/100000000000000000:ℚ) (3603499150075,3609126561326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30270346686762,30430420523255), powerIntervalFromScaled (10284286123/6046464000:ℚ) (30507921947557,30670393881244)⟩,⟨powerIntervalFromScaled (862175670142874809/1000000000000000000:ℚ) (8033912162237,8036601393383), powerIntervalFromScaled (92029834932817789/100000000000000000:ℚ) (8846099224396,8847757546654)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (327044821429/205579776000:ℚ) (26510411269386,26633775463465), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26700637667778,26825800394100)⟩,⟨powerIntervalFromScaled (468395162540671231/1000000000000000000:ℚ) (3264082774644,3269674606260), powerIntervalFromScaled (2590671139815349/5000000000000000:ℚ) (3788457480873,3794083387564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26354121222015,26476012649447), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759)⟩,⟨powerIntervalFromScaled (452766157803571231/1000000000000000000:ℚ) (3104591141812,3110147935426), powerIntervalFromScaled (2527307007644849/5000000000000000:ℚ) (3652473246642,3658101642460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (30507921947557,30670393881244), powerIntervalFromScaled (43870629007/25697472000:ℚ) (30746470268962,30911359075695)⟩,⟨powerIntervalFromScaled (868146230357771231/1000000000000000000:ℚ) (8116174948285,8118765267791), powerIntervalFromScaled (4633450480612849/5000000000000000:ℚ) (8936944392370,8938480123254)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26700637667778,26825800394100), powerIntervalFromScaled (65855121911/41115955200:ℚ) (26891576621144,27018551168052)⟩,⟨powerIntervalFromScaled (469472346199981707/1000000000000000000:ℚ) (3275169889792,3280763707209), powerIntervalFromScaled (519544034031078729/1000000000000000000:ℚ) (3803684084344,3809309242737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759), powerIntervalFromScaled (164361940061/102789888000:ℚ) (26797039634634,26923116302197)⟩,⟨powerIntervalFromScaled (456918287923781707/1000000000000000000:ℚ) (3146711255694,3152278494332), powerIntervalFromScaled (510000547445578729/1000000000000000000:ℚ) (3700995586347,3706623967492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (30746470268962,30911359075695), powerIntervalFromScaled (11742144531/6852659200:ℚ) (30985992011950,31153316511344)⟩,⟨powerIntervalFromScaled (874055606318381707/1000000000000000000:ℚ) (8197860451619,8200351293754), powerIntervalFromScaled (933020568360278729/1000000000000000000:ℚ) (9027213262382,9028625783037)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (65855121911/41115955200:ℚ) (26891576621144,27018551168052), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27083228371308,27212028056292)⟩,⟨powerIntervalFromScaled (14701942740210969/31250000000000000:ℚ) (3285368499478,3290964092878), powerIntervalFromScaled (260432904915552753/500000000000000000:ℚ) (3817977800239,3823602171379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (26797039634634,26923116302197), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832)⟩,⟨powerIntervalFromScaled (14406514657367219/31250000000000000:ℚ) (3188381543529,3193958267193), powerIntervalFromScaled (257238781892552753/500000000000000000:ℚ) (3749055655872,3754683063711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (30985992011950,31153316511344), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31226487536291,31396266591601)⟩,⟨powerIntervalFromScaled (27496990836479719/31250000000000000:ℚ) (8278958270476,8281349121426), powerIntervalFromScaled (469644831681002753/500000000000000000:ℚ) (9116894821571,9118183568898)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27083228371308,27212028056292), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (226471418565287231/500000000000000000:ℚ) (3106379682965,3111936937786), powerIntervalFromScaled (108318486605765927/200000000000000000:ℚ) (4044361902145,4049963093125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (223307462689637231/500000000000000000:ℚ) (3042529319081,3048069126594), powerIntervalFromScaled (108318486605765927/200000000000000000:ℚ) (4044361902145,4049963093125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31226487536291,31396266591601), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (433634376814437231/500000000000000000:ℚ) (8104068075557,8106673032411), powerIntervalFromScaled (193998187356025927/200000000000000000:ℚ) (9560191020664,9560848423472)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T6Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T6Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T6Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T6Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T6Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T6Pack4Fast.wy smallRowParametersB0T6Pack4Fast.wz smallRowParametersB0T6Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T7Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7149618273129/8000000000000:ℚ),(3235194273129/8000000000000:ℚ),(99407/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1049220092207,1060491132061), powerIntervalFromScaled (44982853/535364000:ℚ) (53762496434,55110639230)⟩,⟨powerIntervalFromScaled (2688124821587231/500000000000000000:ℚ) (4464320278,4517282586), powerIntervalFromScaled (61917245495247577/100000000000000000:ℚ) (4928040945200,4933375272508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (3978399/2141456000:ℚ) (17281771,18403411)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55838343008077577/100000000000000000:ℚ) (4230816597685,4236384095703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (12240313/401523000:ℚ) (6330138645,6554995553)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55838343008077577/100000000000000000:ℚ) (4230816597685,4236384095703)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (53762496434,55110639230), powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196)⟩,⟨powerIntervalFromScaled (485478845680233111/1000000000000000000:ℚ) (3441340150203,3446956960356), powerIntervalFromScaled (217993760261232311/250000000000000000:ℚ) (8169070635333,8171596680443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (17281771,18403411), powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467)⟩,⟨powerIntervalFromScaled (464536888753133111/1000000000000000000:ℚ) (3224470445461,3230054710362), powerIntervalFromScaled (216615562236207311/250000000000000000:ℚ) (8092945573645,8095563953392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (6330138645,6554995553), powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388)⟩,⟨powerIntervalFromScaled (437052986061033111/1000000000000000000:ℚ) (2946862347758,2952372164903), powerIntervalFromScaled (216457740814357311/250000000000000000:ℚ) (8084242954804,8086871820799)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196), powerIntervalFromScaled (257351689/1070728000:ℚ) (493843101013,500934003200)⟩,⟨powerIntervalFromScaled (203638401530810241/250000000000000000:ℚ) (7387550561216,7390971117512), powerIntervalFromScaled (905177487125469547/1000000000000000000:ℚ) (8632384274550,8634325351906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (461383441109,468159093467), powerIntervalFromScaled (7463809213/25697472000:ℚ) (736339282958,745499349759)⟩,⟨powerIntervalFromScaled (197524267866835241/250000000000000000:ℚ) (7062473931795,7066230098626), powerIntervalFromScaled (884466720057969547/1000000000000000000:ℚ) (8342413890948,8344725656519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1123620432172,1135322019253)⟩,⟨powerIntervalFromScaled (187778701129485241/250000000000000000:ℚ) (6554187423969,6558422118587), powerIntervalFromScaled (857219359952369547/1000000000000000000:ℚ) (7965829463581,7968599584222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (493843101013,500934003200), powerIntervalFromScaled (5106487/16730125:ℚ) (817625870506,827386430649)⟩,⟨powerIntervalFromScaled (16924608184104403/20000000000000000:ℚ) (7815547423402,7818492938764), powerIntervalFromScaled (467971578852699861/500000000000000000:ℚ) (9068986321767,9070341358064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (736339282958,745499349759), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833)⟩,⟨powerIntervalFromScaled (16397730911736403/20000000000000000:ℚ) (7459060357405,7462404120944), powerIntervalFromScaled (455846769755449861/500000000000000000:ℚ) (8724273963915,8726094445272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1123620432172,1135322019253), powerIntervalFromScaled (674132563/1606092000:ℚ) (1601315881959,1615277940939)⟩,⟨powerIntervalFromScaled (15348825163524403/20000000000000000:ℚ) (6765575355154,6769618094315), powerIntervalFromScaled (436482712294749861/500000000000000000:ℚ) (8182770990248,8185280302429)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (817625870506,827386430649), powerIntervalFromScaled (144618763/428291200:ℚ) (1011822625962,1022867857944)⟩,⟨powerIntervalFromScaled (881637478384432831/1000000000000000000:ℚ) (8303050581652,8305411493259), powerIntervalFromScaled (927442830963281887/1000000000000000000:ℚ) (8947662618714,8949183792581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1079376580441,1090825066833), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1276864553479,1289380539872)⟩,⟨powerIntervalFromScaled (854986210191632831/1000000000000000000:ℚ) (7935214785420,7938020990398), powerIntervalFromScaled (901267759969781887/1000000000000000000:ℚ) (8577399977973,8579412503524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1601315881959,1615277940939), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1873661636139,1888591913719)⟩,⟨powerIntervalFromScaled (795065072806932831/1000000000000000000:ℚ) (7128126163843,7131816359399), powerIntervalFromScaled (849073829817981887/1000000000000000000:ℚ) (7854344712894,7857245366972)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (1011822625962,1022867857944), powerIntervalFromScaled (396278647/1070728000:ℚ) (1227886967009,1240152732747)⟩,⟨powerIntervalFromScaled (883918138821182227/1000000000000000000:ℚ) (8334776774051,8337098096962), powerIntervalFromScaled (464803924709880749/500000000000000000:ℚ) (8978513506992,8979992671230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1276864553479,1289380539872), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856)⟩,⟨powerIntervalFromScaled (857394805610282227/1000000000000000000:ℚ) (7968236292490,7971003568668), powerIntervalFromScaled (451551828334030749/500000000000000000:ℚ) (8603204925188,8605183985847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1873661636139,1888591913719), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2168589544018,2184356092932)⟩,⟨powerIntervalFromScaled (789497802802682227/1000000000000000000:ℚ) (7054567838629,7058331887262), powerIntervalFromScaled (421711974201030749/500000000000000000:ℚ) (7777315258497,7780304693987)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1227886967009,1240152732747), powerIntervalFromScaled (862020773/2141456000:ℚ) (1466040930599,1479442225101)⟩,⟨powerIntervalFromScaled (881712217296367579/1000000000000000000:ℚ) (8304089653494,8306449271450), powerIntervalFromScaled (92731680253159719/100000000000000000:ℚ) (8945867805201,8947391418070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1491873257483,1505386064856), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258)⟩,⟨powerIntervalFromScaled (855759346980667579/1000000000000000000:ℚ) (7945809561791,7948603299489), powerIntervalFromScaled (90091817348419719/100000000000000000:ℚ) (8572489104465,8574507985220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2168589544018,2184356092932), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2486272482784,2502726668407)⟩,⟨powerIntervalFromScaled (779383772965767579/1000000000000000000:ℚ) (6921566370458,6925460971115), powerIntervalFromScaled (83324654483069719/100000000000000000:ℚ) (7639177952972,7642323674845)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1466040930599,1479442225101), powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891)⟩,⟨powerIntervalFromScaled (218755711035915787/250000000000000000:ℚ) (8211255723089,8213730133392), powerIntervalFromScaled (230143419594187333/250000000000000000:ℚ) (8850006270440,8851659349527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1724545535072,1738970928258), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424)⟩,⟨powerIntervalFromScaled (212522356097590787/250000000000000000:ℚ) (7868217090838,7871101633192), powerIntervalFromScaled (223680804482362333/250000000000000000:ℚ) (8485615124524,8487745717266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2486272482784,2502726668407), powerIntervalFromScaled (882523/1606092:ℚ) (2826873307364,2843850676334)⟩,⟨powerIntervalFromScaled (191182498699840787/250000000000000000:ℚ) (6730321386875,6734396848765), powerIntervalFromScaled (204637630789562333/250000000000000000:ℚ) (7441124673929,7444487796956)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891), powerIntervalFromScaled (107041121/214145600:ℚ) (2315024281716,2331133446991)⟩,⟨powerIntervalFromScaled (416609853752735161/500000000000000000:ℚ) (7638814748320,7641960876118), powerIntervalFromScaled (922063161987969033/1000000000000000000:ℚ) (8871152375241,8872777031047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1975015445782,1990256380424), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397)⟩,⟨powerIntervalFromScaled (405847544982435161/500000000000000000:ℚ) (7349312083240,7352773269850), powerIntervalFromScaled (897210599724269033/1000000000000000000:ℚ) (8520462229700,8522548174588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2826873307364,2843850676334), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3577436686075,3594907573845)⟩,⟨powerIntervalFromScaled (353421147410035161/500000000000000000:ℚ) (5991993742127,5996687315942), powerIntervalFromScaled (812024813566069033/1000000000000000000:ℚ) (7353719541454,7357176060381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2315024281716,2331133446991), powerIntervalFromScaled (151167271/267682000:ℚ) (2994880204856,3012042318155)⟩,⟨powerIntervalFromScaled (792951224540933071/1000000000000000000:ℚ) (7100167669669,7103886072984), powerIntervalFromScaled (176434018936451027/200000000000000000:ℚ) (8310456295850,8312807982966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2529846743966,2546379622397), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695)⟩,⟨powerIntervalFromScaled (776695602086933071/1000000000000000000:ℚ) (6886353997829,6890282511896), powerIntervalFromScaled (172137569691451027/200000000000000000:ℚ) (8013454967952,8016168597355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3577436686075,3594907573845), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4421421618243,4438556286393)⟩,⟨powerIntervalFromScaled (650299827717133071/1000000000000000000:ℚ) (5298099786228,5303247597097), powerIntervalFromScaled (151185770849271027/200000000000000000:ℚ) (6616292485404,6620471849699)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2994880204856,3012042318155), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (162086825340928823/250000000000000000:ℚ) (5274634002969,5279794843953), powerIntervalFromScaled (414100989757312769/500000000000000000:ℚ) (7571004997443,7574226447560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3157300381927,3174598542695), powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979)⟩,⟨powerIntervalFromScaled (162086825340928823/250000000000000000:ℚ) (5274634002969,5279794843953), powerIntervalFromScaled (405979980903762769/500000000000000000:ℚ) (7352852592235,7356310029616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4421421618243,4438556286393), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (342773919087962769/500000000000000000:ℚ) (5727439511377,5732321573578)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (231848676472139759/250000000000000000:ℚ) (8946977239543,8948499344848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4633382876682,4650306844979), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (231848676472139759/250000000000000000:ℚ) (8946977239543,8948499344848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187840082679189759/250000000000000000:ℚ) (6557350332053,6561582230440)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (89889427/66920500:ℚ) (18582913837533,18637828346172)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118716702934782311/250000000000000000:ℚ) (3330875483311,3336478413461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16564524453756,16604380683347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67880511364157311/250000000000000000:ℚ) (1459447496895,1463747882796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22066062321191,22149382616959)⟩,⟨powerIntervalFromScaled (133157855544110337/500000000000000000:ℚ) (1418326479163,1422567854929), powerIntervalFromScaled (206505559704457311/250000000000000000:ℚ) (7541608733178,7544862548635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (89889427/66920500:ℚ) (18582913837533,18637828346172), powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088)⟩,⟨powerIntervalFromScaled (114264181853133111/1000000000000000000:ℚ) (406720331754,408716355319), powerIntervalFromScaled (359045400401115257/500000000000000000:ℚ) (6133287821559,6137873364780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16564524453756,16604380683347), powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (224275922697365257/500000000000000000:ℚ) (3062027922436,3067573273373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22066062321191,22149382616959), powerIntervalFromScaled (79676453/50190375:ℚ) (26393079037025,26515337159467)⟩,⟨powerIntervalFromScaled (462579030218933111/1000000000000000000:ℚ) (3204429161012,3210009314736), powerIntervalFromScaled (552767667520065257/500000000000000000:ℚ) (11593729480160,11596354907632)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088), powerIntervalFromScaled (1646621269/1070728000:ℚ) (24689970898842,24796462243226)⟩,⟨powerIntervalFromScaled (3984944160676721/10000000000000000:ℚ) (2571266647200,2576611224097), powerIntervalFromScaled (73738956606897577/100000000000000000:ℚ) (6378162119433,6382548724388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (19880344727531,19945502263013), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21657357216661,21737198990501)⟩,⟨powerIntervalFromScaled (1311912401333721/10000000000000000:ℚ) (498723142985,501014457202), powerIntervalFromScaled (43146324079647577/100000000000000000:ℚ) (2891395601859,2896885865273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26393079037025,26515337159467), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28709105058882,28853646088086)⟩,⟨powerIntervalFromScaled (7824646710827721/10000000000000000:ℚ) (6961994257493,6965849584315), powerIntervalFromScaled (114310795055497577/100000000000000000:ℚ) (12179143443813,12182820303139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (1646621269/1070728000:ℚ) (24689970898842,24796462243226), powerIntervalFromScaled (429021187/267682000:ℚ) (26928062117636,27055383618656)⟩,⟨powerIntervalFromScaled (489371736977008391/1000000000000000000:ℚ) (3482153212161,3487773769501), powerIntervalFromScaled (425103783817263171/500000000000000000:ℚ) (7869831365322,7872714030390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21657357216661,21737198990501), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861)⟩,⟨powerIntervalFromScaled (186110368758908391/1000000000000000000:ℚ) (835684350618,838861515856), powerIntervalFromScaled (252841724027513171/500000000000000000:ℚ) (3654842060020,3660470477897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28709105058882,28853646088086), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31127359620862,31296125869182)⟩,⟨powerIntervalFromScaled (891285152981008391/1000000000000000000:ℚ) (8437525286867,8439717135696), powerIntervalFromScaled (637140896343563171/500000000000000000:ℚ) (14294018171624,14301839364990)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (26928062117636,27055383618656), powerIntervalFromScaled (1785548227/1070728000:ℚ) (29268070502794,29418126881941)⟩,⟨powerIntervalFromScaled (580358456479644583/1000000000000000000:ℚ) (4478893683735,4484396966890), powerIntervalFromScaled (963324177238916861/1000000000000000000:ℚ) (9463353435267,9464151485070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23514208622804,23610142422861), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25451212370683,25564683474399)⟩,⟨powerIntervalFromScaled (238973106996444583/1000000000000000000:ℚ) (1208717357322,1212628349807), powerIntervalFromScaled (577979836484716861/1000000000000000000:ℚ) (4451821855409,4457333188468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31127359620862,31296125869182), powerIntervalFromScaled (5724464303/3212184000:ℚ) (33648237261080,33843218824543)⟩,⟨powerIntervalFromScaled (1000288206802244583/1000000000000000000:ℚ) (10004248267139,10004254773299), powerIntervalFromScaled (1405833371499116861/1000000000000000000:ℚ) (16521317482810,16534023022348)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (29268070502794,29418126881941), powerIntervalFromScaled (3640559933/2141456000:ℚ) (30476420848643,30638574295326)⟩,⟨powerIntervalFromScaled (744161085881471231/1000000000000000000:ℚ) (6464813229702,6469125969319), powerIntervalFromScaled (95204501729845469/100000000000000000:ℚ) (9300244834306,9301276355159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25451212370683,25564683474399), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26449866382615,26572659517614)⟩,⟨powerIntervalFromScaled (362475272670371231/1000000000000000000:ℚ) (2235686732926,2240812827923), powerIntervalFromScaled (54545353952725469/100000000000000000:ℚ) (4086996998140,4092591622193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (33648237261080,33843218824543), powerIntervalFromScaled (11657319043/6424368000:ℚ) (34947279394215,35156129438152)⟩,⟨powerIntervalFromScaled (1182177761710071231/1000000000000000000:ℚ) (12797631571616,12802466133498), powerIntervalFromScaled (140380053158105469/100000000000000000:ℚ) (16486117450174,16498742038800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/2141456000:ℚ) (30476420848643,30638574295326), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (396131042432037231/500000000000000000:ℚ) (7091060532129,7094788087503), powerIntervalFromScaled (1006203546521778729/1000000000000000000:ℚ) (10091570428087,10091711277965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26449866382615,26572659517614), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (194803319130637231/500000000000000000:ℚ) (2487061436989,2492357856351), powerIntervalFromScaled (577805042770478729/1000000000000000000:ℚ) (4449834561849,4455346475943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (34947279394215,35156129438152), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (619673969710637231/500000000000000000:ℚ) (13720207060633,13726853120090), powerIntervalFromScaled (1467224181180678729/1000000000000000000:ℚ) (17595627460194,17610857871549)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T7Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T7Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1049220092207,1060491132061), powerIntervalFromScaled (221487453/428291200:ℚ) (2487236333611,2503692298880)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40820133252567577/100000000000000000:ℚ) (2664259493326,2669652356635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (461763727/1070728000:ℚ) (1695519472392,1709839616336)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2487236333611,2503692298880), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3450760833391,3468205615308)⟩,⟨powerIntervalFromScaled (164532236569033111/1000000000000000000:ℚ) (696686174888,699529410327), powerIntervalFromScaled (230328992866165257/500000000000000000:ℚ) (3184803937737,3190379879899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1466770961789,1480175437258), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2214489889589,2230368742604)⟩,⟨powerIntervalFromScaled (288315923839433111/1000000000000000000:ℚ) (1594642059959,1599124207925), powerIntervalFromScaled (281352261457265257/500000000000000000:ℚ) (4279236739403,4284793410484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1695519472392,1709839616336), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2644452037637,2661175032360)⟩,⟨powerIntervalFromScaled (245235294863833111/1000000000000000000:ℚ) (1255764499253,1259754176491), powerIntervalFromScaled (269914835927115257/500000000000000000:ℚ) (4024945157401,4030549111814)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3450760833391,3468205615308), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3994965414219,4012375664456)⟩,⟨powerIntervalFromScaled (153086680270710337/500000000000000000:ℚ) (1742568956602,1747229909824), powerIntervalFromScaled (223844190443475019/500000000000000000:ℚ) (3053330626973,3058873528812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2214489889589,2230368742604), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2649322185252,2666052729328)⟩,⟨powerIntervalFromScaled (220402827027110337/500000000000000000:ℚ) (2984290115250,2989812222759), powerIntervalFromScaled (285657737633575019/500000000000000000:ℚ) (4376255291900,4381787758681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2644452037637,2661175032360), powerIntervalFromScaled (499341369/856582400:ℚ) (3202402570337,3219731390028)⟩,⟨powerIntervalFromScaled (192718893992110337/500000000000000000:ℚ) (2447877421693,2453149953313), powerIntervalFromScaled (264159630231175019/500000000000000000:ℚ) (3898902448898,3904520829197)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3994965414219,4012375664456), powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357)⟩,⟨powerIntervalFromScaled (41376330255583131/125000000000000000:ℚ) (1955218371718,1960103043036), powerIntervalFromScaled (116741858925007311/250000000000000000:ℚ) (3249406331495,3254995445830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2649322185252,2666052729328), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779)⟩,⟨powerIntervalFromScaled (59571491375308131/125000000000000000:ℚ) (3348546219491,3354151741598), powerIntervalFromScaled (150382939649182311/250000000000000000:ℚ) (4722191450861,4727611341325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3202402570337,3219731390028), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501)⟩,⟨powerIntervalFromScaled (50926026428783131/125000000000000000:ℚ) (2656621434826,2662010521629), powerIntervalFromScaled (136555930022057311/250000000000000000:ℚ) (4095518721895,4101111951626)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4890233651229,4906840953865)⟩,⟨powerIntervalFromScaled (93490727764185241/250000000000000000:ℚ) (2341065403539,2346267900540), powerIntervalFromScaled (441597768980969039/1000000000000000000:ℚ) (2992209841960,2997734457787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3378877323738,3396297537755)⟩,⟨powerIntervalFromScaled (131254313166935241/250000000000000000:ℚ) (3862983885733,3868605245196), powerIntervalFromScaled (587188500597669039/1000000000000000000:ℚ) (4556922151892,4562400839058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4145280881169,4162617481881)⟩,⟨powerIntervalFromScaled (112096314563785241/250000000000000000:ℚ) (3060349342753,3065894223959), powerIntervalFromScaled (518043599264669039/1000000000000000000:ℚ) (3787479320220,3793105271788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4890233651229,4906840953865), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5209862463879,5225986867907)⟩,⟨powerIntervalFromScaled (187694222310618441/500000000000000000:ℚ) (2354250963907,2359462503058), powerIntervalFromScaled (441581699045969547/1000000000000000000:ℚ) (2992049104192,2997573669430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3378877323738,3396297537755), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020)⟩,⟨powerIntervalFromScaled (265977054404968441/500000000000000000:ℚ) (3938565361747,3944179864812), powerIntervalFromScaled (592717331795069547/1000000000000000000:ℚ) (4620402710398,4625859879286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4145280881169,4162617481881), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4488084886506,4505158368059)⟩,⟨powerIntervalFromScaled (223735647303018441/500000000000000000:ℚ) (3051145268729,3056687549236), powerIntervalFromScaled (516076976051969547/1000000000000000000:ℚ) (3766273526400,3771900355752)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5209862463879,5225986867907), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5540153691675,5555681615492)⟩,⟨powerIntervalFromScaled (7468017814418403/20000000000000000:ℚ) (2335873531585,2341072437059), powerIntervalFromScaled (54768491911558201/125000000000000000:ℚ) (2957767230663,2963280703348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3642854230648,3660330226020), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3917296486794,3934734355190)⟩,⟨powerIntervalFromScaled (10709912335022403/20000000000000000:ℚ) (3977334092196,3982944215297), powerIntervalFromScaled (74356094826945701/125000000000000000:ℚ) (4644950730943,4650399220285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4488084886506,4505158368059), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4845245183388,4861912661668)⟩,⟨powerIntervalFromScaled (8855555722066403/20000000000000000:ℚ) (3004020442419,3009548739349), powerIntervalFromScaled (63790711628720701/125000000000000000:ℚ) (3704479232982,3710107575501)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5540153691675,5555681615492), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5881141561811,5895955976345)⟩,⟨powerIntervalFromScaled (184006698442698771/500000000000000000:ℚ) (2286293719387,2291457432570), powerIntervalFromScaled (215656049319599861/500000000000000000:ℚ) (2889900552591,2895390266571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3917296486794,3934734355190), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610)⟩,⟨powerIntervalFromScaled (267827212479448771/500000000000000000:ℚ) (3979075426514,3984685339287), powerIntervalFromScaled (296798909563649861/500000000000000000:ℚ) (4630538352206,4635991961491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4845245183388,4861912661668), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5216819206382,5232932047015)⟩,⟨powerIntervalFromScaled (217157894909198771/500000000000000000:ℚ) (2919658815557,2925159244019), powerIntervalFromScaled (250401474733949861/500000000000000000:ℚ) (3602890852208,3608518244861)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5881141561811,5895955976345), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6232859437541,6246839944657)⟩,⟨powerIntervalFromScaled (359240269713132831/1000000000000000000:ℚ) (2206295055871,2211398500813), powerIntervalFromScaled (421091261832781887/1000000000000000000:ℚ) (2789380542670,2794830570273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4202243802588,4219545695610), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011)⟩,⟨powerIntervalFromScaled (532444369777732831/1000000000000000000:ℚ) (3943924918572,3949538850751), powerIntervalFromScaled (588981037755081887/1000000000000000000:ℚ) (4577472539391,4582944407543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5216819206382,5232932047015), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5602862595629,5618266575777)⟩,⟨powerIntervalFromScaled (422097606601132831/1000000000000000000:ℚ) (2799226720506,2804680877077), powerIntervalFromScaled (487523497375681887/1000000000000000000:ℚ) (3462756920815,3468375789044)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6232859437541,6246839944657), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6595339863224,6608362770242)⟩,⟨powerIntervalFromScaled (347097135071682227/1000000000000000000:ℚ) (2097095390813,2102109370694), powerIntervalFromScaled (203752084130930749/500000000000000000:ℚ) (2657545159504,2662934704810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4497734709619,4514798944011), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359)⟩,⟨powerIntervalFromScaled (525880633159982227/1000000000000000000:ℚ) (3872365204977,3877985835400), powerIntervalFromScaled (290508320527030749/500000000000000000:ℚ) (4486394037816,4491895046407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5602862595629,5618266575777), powerIntervalFromScaled (10088728283/12848736000:ℚ) (6003429311894,6017964772213)⟩,⟨powerIntervalFromScaled (406136934874582227/1000000000000000000:ℚ) (2644393323745,2649776294595), powerIntervalFromScaled (235251926226530749/500000000000000000:ℚ) (3285798222197,3291393889365)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6595339863224,6608362770242), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6968614605866,6980552996502)⟩,⟨powerIntervalFromScaled (331601140156267579/1000000000000000000:ℚ) (1960369455246,1965259090263), powerIntervalFromScaled (39057151291009719/100000000000000000:ℚ) (2496159089756,2501460919681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4803806632584,4820527789359), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732)⟩,⟨powerIntervalFromScaled (515979942533267579/1000000000000000000:ℚ) (3765228223610,3770855091518), powerIntervalFromScaled (56972483597409719/100000000000000000:ℚ) (4358280964911,4363818166251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (6003429311894,6017964772213), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6418571740708,6432073728368)⟩,⟨powerIntervalFromScaled (386449066969667579/1000000000000000000:ℚ) (2457364223998,2462642626508), powerIntervalFromScaled (44976256804309719/100000000000000000:ℚ) (3074236426393,3079785151449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6968614605866,6980552996502), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7352714693529,7363438495506)⟩,⟨powerIntervalFromScaled (78192803220540787/250000000000000000:ℚ) (1798285206106,1803008430065), powerIntervalFromScaled (92579077712512333/250000000000000000:ℚ) (2307444889004,2312623814652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5120495954720,5136764972732), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928)⟩,⟨powerIntervalFromScaled (125690207059990787/250000000000000000:ℚ) (3623702967099,3629330907048), powerIntervalFromScaled (138782043991162333/250000000000000000:ℚ) (4194457330724,4200032402520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6418571740708,6432073728368), powerIntervalFromScaled (536919011/642436800:ℚ) (6848340786942,6860639190504)⟩,⟨powerIntervalFromScaled (90762785845590787/250000000000000000:ℚ) (2240931958346,2246062033070), powerIntervalFromScaled (106330149341462333/250000000000000000:ℚ) (2830835988167,2836303042932)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7352714693529,7363438495506), powerIntervalFromScaled (814772927/856582400:ℚ) (8997965115348,9002468919379)⟩,⟨powerIntervalFromScaled (83043080133335161/500000000000000000:ℚ) (706421090156,709289007193), powerIntervalFromScaled (75680210700191027/200000000000000000:ℚ) (2382194727850,2387425057109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5447838077497,5463542341928), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846)⟩,⟨powerIntervalFromScaled (189333423459985161/500000000000000000:ℚ) (2384665223890,2389897190160), powerIntervalFromScaled (113777743020831027/200000000000000000:ℚ) (4348842318515,4354381960719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6848340786942,6860639190504), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8714654043659,8720338144725)⟩,⟨powerIntervalFromScaled (97149618866035161/500000000000000000:ℚ) (890528472527,893827283580), powerIntervalFromScaled (85767688831931027/200000000000000000:ℚ) (2865467447969,2870948014647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8997965115348,9002468919379), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (7876163295028823/250000000000000000:ℚ) (60717661661,61193310139), powerIntervalFromScaled (113946744232712769/500000000000000000:ℚ) (1126911917693,1130679347742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6864411178513,6876662052846), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (220624441074462769/500000000000000000:ℚ) (2988720765872,2994244280602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8714654043659,8720338144725), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (7876163295028823/250000000000000000:ℚ) (60717661661,61193310139), powerIntervalFromScaled (128112297817162769/500000000000000000:ℚ) (1339712721669,1343836156593)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (2594629349/2141456000:ℚ) (14964732520874,14993486066049)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3716586066049/10000000000000:ℚ) (2319802187080,2324989862967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15716888944907,15750765417907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4473865417907/10000000000000:ℚ) (3050292218407,3055834255728)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (14964732520874,14993486066049), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17305261419274,17350514037976)⟩,⟨powerIntervalFromScaled (225017516266232831/1000000000000000000:ℚ) (1105981622959,1109710886029), powerIntervalFromScaled (136712293808562333/250000000000000000:ℚ) (4102443331466,4108035408232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12148613450718,12159878117826), powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59935418356662333/250000000000000000:ℚ) (1214460264321,1218381009742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15716888944907,15750765417907), powerIntervalFromScaled (574496653/428291200:ℚ) (18528981110897,18583479037012)⟩,⟨powerIntervalFromScaled (300233158669532831/1000000000000000000:ℚ) (1692892744385,1697495880500), powerIntervalFromScaled (167536418784462333/250000000000000000:ℚ) (5538506335835,5543511628134)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17305261419274,17350514037976), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18542456594847,18597058536624)⟩,⟨powerIntervalFromScaled (8082303883950403/20000000000000000:ℚ) (2624984200433,2630357285956), powerIntervalFromScaled (294826660734549861/500000000000000000:ℚ) (4585187565734,4590656837453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14255351093219,14279439019900), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15375028054603,15406554213665)⟩,⟨powerIntervalFromScaled (1982483231840403/20000000000000000:ℚ) (329738591101,331463129954), powerIntervalFromScaled (135301444586599861/500000000000000000:ℚ) (1452160228770,1456450287952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18528981110897,18583479037012), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20026131409048,20092465815538)⟩,⟨powerIntervalFromScaled (10529743267196403/20000000000000000:ℚ) (3878960028555,3884580125681), powerIntervalFromScaled (369597024680249861/500000000000000000:ℚ) (6401216140693,6405583267923)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18542456594847,18597058536624), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19177851974124,19237411222773)⟩,⟨powerIntervalFromScaled (248426395448318441/500000000000000000:ℚ) (3561018857469,3566644591027), powerIntervalFromScaled (598966186446169547/1000000000000000000:ℚ) (4692490518335,4697921635983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15375028054603,15406554213665), powerIntervalFromScaled (12838749773/10278988800:ℚ) (15951514300693,15987024517169)⟩,⟨powerIntervalFromScaled (90054968436118441/500000000000000000:ℚ) (796217657318,799303890956), powerIntervalFromScaled (273927515885769547/1000000000000000000:ℚ) (1478574172824,1482901398680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20026131409048,20092465815538), powerIntervalFromScaled (12139584997/8565824000:ℚ) (20797582522205,20870228457756)⟩,⟨powerIntervalFromScaled (322610136158368441/500000000000000000:ℚ) (5237122928306,5242304266901), powerIntervalFromScaled (762247909944469547/1000000000000000000:ℚ) (6698099515093,6702204638645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19177851974124,19237411222773), powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175)⟩,⟨powerIntervalFromScaled (131763050963910241/250000000000000000:ℚ) (3885106989183,3890726573794), powerIntervalFromScaled (633258760363869039/1000000000000000000:ℚ) (5094435483394,5099691015916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (15951514300693,15987024517169), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919)⟩,⟨powerIntervalFromScaled (51104609128135241/250000000000000000:ℚ) (959834337299,963279502929), powerIntervalFromScaled (302220891138269039/1000000000000000000:ℚ) (1709463960754,1714086628577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (20797582522205,20870228457756), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063)⟩,⟨powerIntervalFromScaled (172256314665935241/250000000000000000:ℚ) (5770377933821,5775230650392), powerIntervalFromScaled (810695492852669039/1000000000000000000:ℚ) (7335955549177,7339430856259)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20482328284256,20552378112755)⟩,⟨powerIntervalFromScaled (139000098725632519/250000000000000000:ℚ) (4204189570806,4209762662382), powerIntervalFromScaled (166580447099357311/250000000000000000:ℚ) (5491917716459,5496951895087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17137879749794,17181899427464)⟩,⟨powerIntervalFromScaled (56866478232932519/250000000000000000:ℚ) (1123792172044,1127553951180), powerIntervalFromScaled (82318479967082311/250000000000000000:ℚ) (1940093813627,1944963790370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063), powerIntervalFromScaled (443741869/302323200:ℚ) (22386374157411,22472446099742)⟩,⟨powerIntervalFromScaled (182996376927682519/250000000000000000:ℚ) (6309280784837,6313724825645), powerIntervalFromScaled (214582146774032311/250000000000000000:ℚ) (7981050200269,7983802313904)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (35/64:ℚ) (2798619323582,2815561044515)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20482328284256,20552378112755), powerIntervalFromScaled (48578231983/34263296000:ℚ) (20815478049572,20888272045598)⟩,⟨powerIntervalFromScaled (120606964999337593/200000000000000000:ℚ) (4739620102242,4745033271510), powerIntervalFromScaled (664264342689188703/1000000000000000000:ℚ) (5466903251708,5471952691223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17137879749794,17181899427464), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17441441883839,17487703347278)⟩,⟨powerIntervalFromScaled (53717994310097593/200000000000000000:ℚ) (1436242553390,1440509860687), powerIntervalFromScaled (324207472857188703/1000000000000000000:ℚ) (1896188910468,1901015203232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22386374157411,22472446099742), powerIntervalFromScaled (76085769667/51394944000:ℚ) (22793151971277,22882750036965)⟩,⟨powerIntervalFromScaled (158687882462437593/200000000000000000:ℚ) (7106621463326,7110333370211), powerIntervalFromScaled (863712141825888703/1000000000000000000:ℚ) (8055055933562,8057719864016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2798619323582,2815561044515), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (20815478049572,20888272045598), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21151444439157,21227031729623)⟩,⟨powerIntervalFromScaled (77124959167195631/125000000000000000:ℚ) (4902534030960,4907879685065), powerIntervalFromScaled (339707835230640721/500000000000000000:ℚ) (5651973430820,5656905875148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17441441883839,17487703347278), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850)⟩,⟨powerIntervalFromScaled (34949507095533131/125000000000000000:ℚ) (1523962903594,1528352315060), powerIntervalFromScaled (168173578441990721/500000000000000000:ℚ) (2001928671424,2006857600801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (22793151971277,22882750036965), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23203768366303,23296961195322)⟩,⟨powerIntervalFromScaled (101845883188508131/125000000000000000:ℚ) (7390408583059,7393826090402), powerIntervalFromScaled (443204308515590721/500000000000000000:ℚ) (8369466284833,8371744110337)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21151444439157,21227031729623), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21490229601372,21568659569334)⟩,⟨powerIntervalFromScaled (315322884575746701/500000000000000000:ℚ) (5063435031763,5068705882059), powerIntervalFromScaled (347125210579725019/500000000000000000:ℚ) (5835091260538,5839898828662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17747797021824,17796346593850), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18056947480575,18107831758061)⟩,⟨powerIntervalFromScaled (145140513709096701/500000000000000000:ℚ) (1610712427215,1615214983776), powerIntervalFromScaled (174083820016075019/500000000000000000:ℚ) (2106650086614,2111672235402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23203768366303,23296961195322), powerIntervalFromScaled (77385073541/51394944000:ℚ) (23618226607540,23715083230745)⟩,⟨powerIntervalFromScaled (417939080933046701/500000000000000000:ℚ) (7674820150041,7677925909285), powerIntervalFromScaled (454446393650275019/500000000000000000:ℚ) (8684739162783,8686611711634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21490229601372,21568659569334), powerIntervalFromScaled (24846813023/17131648000:ℚ) (21831835669938,21913157953038)⟩,⟨powerIntervalFromScaled (32198583987874309/50000000000000000:ℚ) (5222169261783,5227358657397), powerIntervalFromScaled (44297935043893671/62500000000000000:ℚ) (6016094344803,6020769848555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18056947480575,18107831758061), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821)⟩,⟨powerIntervalFromScaled (15032173383889309/50000000000000000:ℚ) (1696309119088,1700916302159), powerIntervalFromScaled (22479206661287421/62500000000000000:ℚ) (2210167714561,2215274177978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (23618226607540,23715083230745), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24036529935253,24137119771721)⟩,⟨powerIntervalFromScaled (42838569018714309/50000000000000000:ℚ) (7959684976963,7962462354306), powerIntervalFromScaled (58197696410662421/62500000000000000:ℚ) (9000697117547,9002145974320)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (21831835669938,21913157953038), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22176264764151,22260529253069)⟩,⟨powerIntervalFromScaled (328488005309037049/500000000000000000:ℚ) (5378588596151,5383690510832), powerIntervalFromScaled (361481849582843767/500000000000000000:ℚ) (6194825913582,6199362844732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18368895559761,18422161411821), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18683643542163,18739338108360)⟩,⟨powerIntervalFromScaled (155340999800187049/500000000000000000:ℚ) (1780581470574,1785285198464), powerIntervalFromScaled (185422292347393767/500000000000000000:ℚ) (2312305685645,2317488065287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24036529935253,24137119771721), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24458681565318,24563074419730)⟩,⟨powerIntervalFromScaled (438722718574787049/500000000000000000:ℚ) (8244837146097,8247270215878), powerIntervalFromScaled (476609107915893767/500000000000000000:ℚ) (9317167866673,9318175365915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22176264764151,22260529253069), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22523518989086,22610775826018)⟩,⟨powerIntervalFromScaled (334828701701060337/500000000000000000:ℚ) (5532550371813,5537559390473), powerIntervalFromScaled (368419544247378533/500000000000000000:ℚ) (6371134578465,6375527095509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18683643542163,18739338108360), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519)⟩,⟨powerIntervalFromScaled (160197640601660337/500000000000000000:ℚ) (1863367622608,1868160244939), powerIntervalFromScaled (190848972072428533/500000000000000000:ℚ) (2412896998032,2418147394341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24458681565318,24563074419730), powerIntervalFromScaled (9916753669/6424368000:ℚ) (24884684689601,24992950749662)⟩,⟨powerIntervalFromScaled (448949541759410337/500000000000000000:ℚ) (8530115716591,8532189254420), powerIntervalFromScaled (487528290429578533/500000000000000000:ℚ) (9633984017646,9634533237315)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (81/128:ℚ) (3807942254224,3825406604945)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22523518989086,22610775826018), powerIntervalFromScaled (101246242197/68526592000:ℚ) (22698206179568,22786978072019)⟩,⟨powerIntervalFromScaled (138654924295111459/200000000000000000:ℚ) (5822988368062,5827804463716), powerIntervalFromScaled (366349713147665257/500000000000000000:ℚ) (6318366712644,6322803242763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19001193693932,19059364382519), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19161020287019,19220446898382)⟩,⟨powerIntervalFromScaled (68208418392031459/200000000000000000:ℚ) (2043316278286,2048283027582), powerIntervalFromScaled (188023154465815257/500000000000000000:ℚ) (2360343971266,2365559650563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (24884684689601,24992950749662), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25099131553063,25209360655334)⟩,⟨powerIntervalFromScaled (185878238305411459/200000000000000000:ℚ) (8975424652355,8976908029983), powerIntervalFromScaled (487468842313415257/500000000000000000:ℚ) (9632249918253,9632801690100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3807942254224,3825406604945), powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (22698206179568,22786978072019), powerIntervalFromScaled (50809020109/34263296000:ℚ) (22873600435790,22963900012949)⟩,⟨powerIntervalFromScaled (349741626619710047/500000000000000000:ℚ) (5900132434372,5904893520523), powerIntervalFromScaled (46205135076769609/62500000000000000:ℚ) (6402342542041,6406708714351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19161020287019,19220446898382), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19321548264848,19382242751021)⟩,⟨powerIntervalFromScaled (172882331992260047/500000000000000000:ℚ) (2085222131682,2090225867520), powerIntervalFromScaled (23819777189719609/62500000000000000:ℚ) (2407472490955,2412719385484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25099131553063,25209360655334), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25314542476342,25426752310232)⟩,⟨powerIntervalFromScaled (469787895294460047/500000000000000000:ℚ) (9120994789715,9122277846207), powerIntervalFromScaled (61597961934788359/62500000000000000:ℚ) (9787681175880,9788002307487)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074), powerIntervalFromScaled (83/128:ℚ) (4009052457762,4026456928287)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (22873600435790,22963900012949), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23049702016972,23141541939050)⟩,⟨powerIntervalFromScaled (705610522233003297/1000000000000000000:ℚ) (5976585912437,5981290961116), powerIntervalFromScaled (745783604284804889/1000000000000000000:ℚ) (6485631582634,6489926310520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19321548264848,19382242751021), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19482777906124,19544752252241)⟩,⟨powerIntervalFromScaled (350405305138803297/1000000000000000000:ℚ) (2126667354963,2131706403144), powerIntervalFromScaled (386104635603904889/1000000000000000000:ℚ) (2454131786202,2459408194627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25314542476342,25426752310232), powerIntervalFromScaled (32123402903/20557977600:ℚ) (25530917851837,25645126153924)⟩,⟨powerIntervalFromScaled (949704726288203297/1000000000000000000:ℚ) (9266516507783,9267595764433), powerIntervalFromScaled (996142025772204889/1000000000000000000:ℚ) (9943101300421,9943188040626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (4009052457762,4026456928287), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23049702016972,23141541939050), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23226511181486,23319904139620)⟩,⟨powerIntervalFromScaled (355828134966778021/500000000000000000:ℚ) (6052332712003,6056980767650), powerIntervalFromScaled (376101788676318511/500000000000000000:ℚ) (6568216918815,6572439192638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19482777906124,19544752252241), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750)⟩,⟨powerIntervalFromScaled (177481929424378021/500000000000000000:ℚ) (2167634761433,2172707500109), powerIntervalFromScaled (195505367332818511/500000000000000000:ℚ) (2500303990974,2505608269128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (25530917851837,25645126153924), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25748258070513,25864482624389)⟩,⟨powerIntervalFromScaled (479888926710028021/500000000000000000:ℚ) (9411971280516,9412843344495), powerIntervalFromScaled (503330712914768511/500000000000000000:ℚ) (10098339804879,10098491117857)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (85/128:ℚ) (4215614574367,4232907788715)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23226511181486,23319904139620), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23404028186855,23498986903023)⟩,⟨powerIntervalFromScaled (143524067944599633/200000000000000000:ℚ) (6127357034603,6131947213173), powerIntervalFromScaled (151708380892287513/200000000000000000:ℚ) (6650081926187,6654230812407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19644709488558,19707975712750), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19807343288877,19871913442163)⟩,⟨powerIntervalFromScaled (71888034086039633/200000000000000000:ℚ) (2208107617821,2213212476826), powerIntervalFromScaled (79166911675087513/200000000000000000:ℚ) (2545971679669,2551302239858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25748258070513,25864482624389), powerIntervalFromScaled (9524489317/6046464000:ℚ) (25966563521915,26084822158033)⟩,⟨powerIntervalFromScaled (193959005725139633/200000000000000000:ℚ) (9557340836515,9558002400396), powerIntervalFromScaled (203425085992487513/200000000000000000:ℚ) (10253438768751,10253831707743)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4215614574367,4232907788715), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23404028186855,23498986903023), powerIntervalFromScaled (51552616151/34263296000:ℚ) (23582253289762,23678790516690)⟩,⟨powerIntervalFromScaled (144700515368655289/200000000000000000:ℚ) (6201643368350,6206174856417), powerIntervalFromScaled (764798411732207777/1000000000000000000:ℚ) (6731210266455,6735284906746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19807343288877,19871913442163), powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014)⟩,⟨powerIntervalFromScaled (72766817409095289/200000000000000000:ℚ) (2248069631042,2253205091192), powerIntervalFromScaled (400575934964607777/1000000000000000000:ℚ) (2591117854761,2596473165045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (25966563521915,26084822158033), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26185834594179,26306145189701)⟩,⟨powerIntervalFromScaled (195951222069855289/200000000000000000:ℚ) (9702607153012,9703054994295), powerIntervalFromScaled (1027533879033307777/1000000000000000000:ℚ) (10408466347984,10409104397348)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (87/128:ℚ) (4427642903453,4444772061675)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (23582253289762,23678790516690), powerIntervalFromScaled (103477030323/68526592000:ℚ) (23761186746056,23859315267127)⟩,⟨powerIntervalFromScaled (29172113134126877/40000000000000000:ℚ) (6275176482955,6279648536812), powerIntervalFromScaled (770972927329068239/1000000000000000000:ℚ) (6811585882542,6815585492899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (19970679582829,20036565749014), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20134718645191,20201932940765)⟩,⟨powerIntervalFromScaled (14725818306394877/40000000000000000:ℚ) (2287504935768,2292669528144), powerIntervalFromScaled (405234694692868239/1000000000000000000:ℚ) (2635725935185,2641104518640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26185834594179,26306145189701), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26406071674041,26528452152688)⟩,⟨powerIntervalFromScaled (39586438351794877/40000000000000000:ℚ) (9847752450095,9847983430727), powerIntervalFromScaled (1037886615885168239/1000000000000000000:ℚ) (10563404199920,10564290755993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4427642903453,4444772061675), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (23761186746056,23859315267127), powerIntervalFromScaled (12981103543/8565824000:ℚ) (23940828810755,24040561439924)⟩,⟨powerIntervalFromScaled (367510471544038767/500000000000000000:ℚ) (6347941424980,6352353369726), powerIntervalFromScaled (777065281412908643/1000000000000000000:ℚ) (6891192993910,6895116863756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20134718645191,20201932940765), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809)⟩,⟨powerIntervalFromScaled (186187066500788767/500000000000000000:ℚ) (2326398082799,2331590388001), powerIntervalFromScaled (409810669801408643/1000000000000000000:ℚ) (2679779745427,2685180179385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26406071674041,26528452152688), powerIntervalFromScaled (819326371/513949440:ℚ) (26627275146848,26751743478750)⟩,⟨powerIntervalFromScaled (499754717943288767/500000000000000000:ℚ) (9992759185182,9992770251072), powerIntervalFromScaled (1048183485295508643/1000000000000000000:ℚ) (10718234218075,10719372589639)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (89/128:ℚ) (4645151448013,4662062352742)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (23940828810755,24040561439924), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24121179738058,24222529319759)⟩,⟨powerIntervalFromScaled (370328385809568701/500000000000000000:ℚ) (6419923513260,6424274741896), powerIntervalFromScaled (783075306096116347/1000000000000000000:ℚ) (6970016092076,6973863583356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20299460749777,20368015323809), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20464906169443,20534813203482)⟩,⟨powerIntervalFromScaled (188259982760668701/500000000000000000:ℚ) (2364734028127,2369952675512), powerIntervalFromScaled (414303694468416347/1000000000000000000:ℚ) (2723263505253,2728684420525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26627275146848,26751743478750), powerIntervalFromScaled (164514926137/102789888000:ℚ) (26849445396572,26976019598116)⟩,⟨powerIntervalFromScaled (504650702614218701/500000000000000000:ℚ) (10137398228231,10137610047700), powerIntervalFromScaled (1058424333931816347/1000000000000000000:ℚ) (10872938526935,10874331935678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4645151448013,4662062352742), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24121179738058,24222529319759), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24302239781341,24405219190402)⟩,⟨powerIntervalFromScaled (746210166215767093/1000000000000000000:ℚ) (6491108334559,6495398307067), powerIntervalFromScaled (789002835399222003/1000000000000000000:ℚ) (7048039936314,7051810482594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20464906169443,20534813203482), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069)⟩,⟨powerIntervalFromScaled (380582809354267093/1000000000000000000:ℚ) (2402498122669,2407741789570), powerIntervalFromScaled (418713604765922003/1000000000000000000:ℚ) (2766161820054,2771601900134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (26849445396572,26976019598116), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27072582805813,27201280939499)⟩,⟨powerIntervalFromScaled (1019036732067167093/1000000000000000000:ℚ) (10281850361539,10282287953986), powerIntervalFromScaled (1068609010308922003/1000000000000000000:ℚ) (11027499476950,11029151057945)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (91/128:ℚ) (4868153927370,4884791009290)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24302239781341,24405219190402), powerIntervalFromScaled (104964222407/68526592000:ℚ) (24484009193172,24588631334726)⟩,⟨powerIntervalFromScaled (75168098080747599/100000000000000000:ℚ) (6561481739365,6565709981793), powerIntervalFromScaled (397423852604178977/500000000000000000:ℚ) (7125249549532,7128942655090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20631055176099,20702326884069), powerIntervalFromScaled (291352211413/205579776000:ℚ) (20797908040710,20870556668812)⟩,⟨powerIntervalFromScaled (38456252028327599/100000000000000000:ℚ) (2439676102621,2444943513550), powerIntervalFromScaled (211520119308478977/500000000000000000:ℚ) (2808459671724,2813917651978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27072582805813,27201280939499), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27296687755817,27427527930111)⟩,⟨powerIntervalFromScaled (102871528325467599/100000000000000000:ℚ) (10426109871836,10426776042384), powerIntervalFromScaled (539368682373428977/500000000000000000:ℚ) (11181899639724,11183812441896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4868153927370,4884791009290), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (24484009193172,24588631334726), powerIntervalFromScaled (26334005107/17131648000:ℚ) (24666488225309,24772766034710)⟩,⟨powerIntervalFromScaled (757069070948379063/1000000000000000000:ℚ) (6631029837901,6635195941435), powerIntervalFromScaled (80060975323541247/100000000000000000:ℚ) (7201630214335,7205245453242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (20797908040710,20870556668812), powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918)⟩,⟨powerIntervalFromScaled (388458955702179063/1000000000000000000:ℚ) (2476254080371,2481544006199), powerIntervalFromScaled (42728343575621247/100000000000000000:ℚ) (2850142410096,2855617076934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27296687755817,27427527930111), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27521760626482,27654760995668)⟩,⟨powerIntervalFromScaled (1038336927212879063/1000000000000000000:ℚ) (10570160196760,10571057668532), powerIntervalFromScaled (108880924933121247/100000000000000000:ℚ) (11336121803391,11338298789995)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (24666488225309,24772766034710), powerIntervalFromScaled (105707818449/68526592000:ℚ) (24849677128711,24957623571445)⟩,⟨powerIntervalFromScaled (762374293782038479/1000000000000000000:ℚ) (6699738996269,6703842616313), powerIntervalFromScaled (100786102372197729/125000000000000000:ℚ) (7277167469219,7280704484425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (20965465033306,21039502859918), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21133726422987,21209165758566)⟩,⟨powerIntervalFromScaled (392271974581738479/1000000000000000000:ℚ) (2512218535955,2517529793087), powerIntervalFromScaled (53930379711210229/125000000000000000:ℚ) (2891195744828,2896685934863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27521760626482,27654760995668), powerIntervalFromScaled (11140902259/6852659200:ℚ) (27747801796368,27882980560404)⟩,⟨powerIntervalFromScaled (1047901533899338479/1000000000000000000:ℚ) (10713984986221,10715116400829), powerIntervalFromScaled (137353064734185229/125000000000000000:ℚ) (11490148968153,11492593017253)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (24849677128711,24957623571445), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25033576153540,25143204225140)⟩,⟨powerIntervalFromScaled (767596508007717981/1000000000000000000:ℚ) (6767595832779,6771636688018), powerIntervalFromScaled (811884743679967179/1000000000000000000:ℚ) (7351847104950,7355305607359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21133726422987,21209165758566), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914)⟩,⟨powerIntervalFromScaled (396001437435317981/1000000000000000000:ℚ) (2547556309009,2552887758536), powerIntervalFromScaled (435518887657367179/1000000000000000000:ℚ) (2931605737770,2937110336967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (27747801796368,27882980560404), powerIntervalFromScaled (83881592911/51394944000:ℚ) (27974811642708,28112187047085)⟩,⟨powerIntervalFromScaled (1057408974773417981/1000000000000000000:ℚ) (10857568098014,10858936016061), powerIntervalFromScaled (1108783025874467179/1000000000000000000:ℚ) (11643964342009,11646678246960)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25033576153540,25143204225140), powerIntervalFromScaled (106451414491/68526592000:ℚ) (25218185549168,25329508275128)⟩,⟨powerIntervalFromScaled (772735573847992647/1000000000000000000:ℚ) (6834587214415,6838565085886), powerIntervalFromScaled (817397370297945817/1000000000000000000:ℚ) (7425655161066,7429034928613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21302692477934,21379545664914), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21472363465408,21550642878106)⟩,⟨powerIntervalFromScaled (399647206287392647/1000000000000000000:ℚ) (2582254591190,2587605138032), powerIntervalFromScaled (439510830595745817/1000000000000000000:ℚ) (2971358795747,2976876738553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (27974811642708,28112187047085), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28202790541418,28342380877013)⟩,⟨powerIntervalFromScaled (1066859122764792647/1000000000000000000:ℚ) (11000893593643,11002500495218), powerIntervalFromScaled (1118684630486445817/1000000000000000000:ℚ) (11797551336608,11800537806534)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (25218185549168,25329508275128), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25403505564181,25516535999874)⟩,⟨powerIntervalFromScaled (777791353016633111/1000000000000000000:ℚ) (6900700253447,6904614983600), powerIntervalFromScaled (102853317932806123/125000000000000000:ℚ) (7498577922544,7501878799263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21472363465408,21550642878106), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283)⟩,⟨powerIntervalFromScaled (403209144640633111/1000000000000000000:ℚ) (2616300919018,2621669511053), powerIntervalFromScaled (55427339137918623/125000000000000000:ℚ) (3010441663754,3015971932219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28202790541418,28342380877013), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28431738867105,28573562470044)⟩,⟨powerIntervalFromScaled (1076251852241633111/1000000000000000000:ℚ) (11143945734252,11145794019436), powerIntervalFromScaled (141066148809931123/125000000000000000:ℚ) (11950893563290,11954155223578)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25403505564181,25516535999874), powerIntervalFromScaled (107195010533/68526592000:ℚ) (25589536446385,25704287676976)⟩,⟨powerIntervalFromScaled (782763708687655781/1000000000000000000:ℚ) (6965922304182,6969773795942), powerIntervalFromScaled (82817210944397577/100000000000000000:ℚ) (7570601916572,7573823811663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21642739651767,21722457696283), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21813821302461,21894990416583)⟩,⟨powerIntervalFromScaled (406687117446255781/1000000000000000000:ℚ) (2649683167144,2655068794328), powerIntervalFromScaled (44724238340467577/100000000000000000:ℚ) (3048841418498,3054383041391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28431738867105,28573562470044), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28661656993079,28805732244592)⟩,⟨powerIntervalFromScaled (1085587038980055781/1000000000000000000:ℚ) (11286708976734,11288800966099), powerIntervalFromScaled (113831656620557577/100000000000000000:ℚ) (12103974829236,12107514222014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (25589536446385,25704287676976), powerIntervalFromScaled (53783404277/34263296000:ℚ) (25776278442811,25892763583176)⟩,⟨powerIntervalFromScaled (787652505466377361/1000000000000000000:ℚ) (7030240959858,7034029175681), powerIntervalFromScaled (166686783224017591/200000000000000000:ℚ) (7641713909478,7644856796371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21813821302461,21894990416583), powerIntervalFromScaled (149579984927/102789888000:ℚ) (21985608682047,22068241335156)⟩,⟨powerIntervalFromScaled (410080991073977361/1000000000000000000:ℚ) (2682389541993,2687791235463), powerIntervalFromScaled (90196338263617591/200000000000000000:ℚ) (3086545462336,3092097514237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28661656993079,28805732244592), powerIntervalFromScaled (17036179357/10278988800:ℚ) (28892545291360,29038890617645)⟩,⟨powerIntervalFromScaled (1094864560135777361/1000000000000000000:ℚ) (11429167969977,11431505905092), powerIntervalFromScaled (229609323913397591/200000000000000000:ℚ) (12256779133781,12260598718415)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (25776278442811,25892763583176), powerIntervalFromScaled (4317544263/2741063680:ℚ) (25963731799720,26081963994361)⟩,⟨powerIntervalFromScaled (792457609359692759/1000000000000000000:ℚ) (7093644049649,7097369010576), powerIntervalFromScaled (838611812941904847/1000000000000000000:ℚ) (7711900903759,7714964819176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (21985608682047,22068241335156), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22158102054192,22242210747166)⟩,⟨powerIntervalFromScaled (413390633283292759/1000000000000000000:ℚ) (2714408575763,2719825406938), powerIntervalFromScaled (454636488222404847/1000000000000000000:ℚ) (3123541517502,3129103117897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (28892545291360,29038890617645), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29124404132689,29273038004771)⟩,⟨powerIntervalFromScaled (1104084294214592759/1000000000000000000:ℚ) (11571307551232,11573893595168), powerIntervalFromScaled (1157719213982904847/1000000000000000000:ℚ) (12409290664838,12413392818418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (4317544263/2741063680:ℚ) (25963731799720,26081963994361), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26151896762608,26271889185572)⟩,⟨powerIntervalFromScaled (797178887748382837/1000000000000000000:ℚ) (7156119635798,7159781420509), powerIntervalFromScaled (168741130180617931/200000000000000000:ℚ) (7781150135246,7784135178255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22158102054192,22242210747166), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797)⟩,⟨powerIntervalFromScaled (416615913195582837/1000000000000000000:ℚ) (2745729120773,2751160200437), powerIntervalFromScaled (91641325405117931/200000000000000000:ℚ) (3159817620679,3165387933038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29124404132689,29273038004771), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29357233886538,29508174820130)⟩,⟨powerIntervalFromScaled (1113246121045282837/1000000000000000000:ℚ) (11713112742620,11715948980455), powerIntervalFromScaled (233466842871777931/200000000000000000:ℚ) (12561493795461,12565880813296)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26151896762608,26271889185572), powerIntervalFromScaled (108682202617/68526592000:ℚ) (26340773576212,26462539431007)⟩,⟨powerIntervalFromScaled (200454052339940117/250000000000000000:ℚ) (7217656010872,7221254754733), powerIntervalFromScaled (212178820627228119/250000000000000000:ℚ) (7849449070371,7852355401442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22331301681681,22416898946797), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22505207826418,22592306227265)⟩,⟨powerIntervalFromScaled (104939175316765117/250000000000000000:ℚ) (2776340344124,2781784821505), powerIntervalFromScaled (115422990533678119/250000000000000000:ℚ) (3195362117853,3200940348704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29357233886538,29508174820130), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29591034921116,29744301476486)⟩,⟨powerIntervalFromScaled (280587480438190117/250000000000000000:ℚ) (11854568747759,11857657187087), powerIntervalFromScaled (294222871764203119/250000000000000000:ℚ) (12713373080525,12718047176634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (108682202617/68526592000:ℚ) (26340773576212,26462539431007), powerIntervalFromScaled (3207470607/2015488000:ℚ) (26530362484513,26653915004029)⟩,⟨powerIntervalFromScaled (806369444241544283/1000000000000000000:ℚ) (7278241695122,7281777589232), powerIntervalFromScaled (426820280873357717/500000000000000000:ℚ) (7916785403551,7919613243606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22505207826418,22592306227265), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22679820749441,22768432880821)⟩,⟨powerIntervalFromScaled (422812869262144283/1000000000000000000:ℚ) (2806231722661,2811688784500), powerIntervalFromScaled (232546174712957717/500000000000000000:ℚ) (3230163659451,3235749057440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29591034921116,29744301476486), powerIntervalFromScaled (1695690209/1007744000:ℚ) (29825807603380,29981418385213)⟩,⟨powerIntervalFromScaled (1131395578731944283/1000000000000000000:ℚ) (11995660948503,11999003519942), powerIntervalFromScaled (593195449932557717/500000000000000000:ℚ) (12864913253509,12869876561118)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (26530362484513,26653915004029), powerIntervalFromScaled (2744939917/1713164800:ℚ) (26911677557385,27038843222131)⟩,⟨powerIntervalFromScaled (7961930158315721/10000000000000000:ℚ) (7143059226930,7146734287628), powerIntervalFromScaled (6857531629317513/7812500000000000:ℚ) (8249256952220,8251684565412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22679820749441,22768432880821), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416)⟩,⟨powerIntervalFromScaled (4111388423243721/10000000000000000:ℚ) (2692610362251,2698016951029), powerIntervalFromScaled (15192633546285677/31250000000000000:ℚ) (3448514909504,3454132431762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (29825807603380,29981418385213), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30298269372594,30458624598399)⟩,⟨powerIntervalFromScaled (11257375277182721/10000000000000000:ℚ) (11907345012738,11910528211573), powerIntervalFromScaled (1191154478690861/976562500000000:ℚ) (13401498863433,13407508035182)⟩⟩])

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (26911677557385,27038843222131), powerIntervalFromScaled (55270596361/34263296000:ℚ) (27295843918163,27426676010249)⟩,⟨powerIntervalFromScaled (804566297334433883/1000000000000000000:ℚ) (7254229351717,7257790248002), powerIntervalFromScaled (443668403396913171/500000000000000000:ℚ) (8382406789456,8384668332503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23031167970167,23122845471416), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23385345414955,23480139037559)⟩,⟨powerIntervalFromScaled (416515338612633883/1000000000000000000:ℚ) (2744750695842,2750181338697), powerIntervalFromScaled (246341554762413171/500000000000000000:ℚ) (3516991574898,3522614751912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30298269372594,30458624598399), powerIntervalFromScaled (87779504533/51394944000:ℚ) (30774622105140,30939796723300)⟩,⟨powerIntervalFromScaled (1143225478855333883/1000000000000000000:ℚ) (12180989141085,12184669384747), powerIntervalFromScaled (619324439049463171/500000000000000000:ℚ) (13708801869546,13715424939990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (27295843918163,27426676010249), powerIntervalFromScaled (27821197191/17131648000:ℚ) (27682863492012,27817415525713)⟩,⟨powerIntervalFromScaled (203150153340996119/250000000000000000:ℚ) (7361418375826,7364866731685), powerIntervalFromScaled (35862799416668467/40000000000000000:ℚ) (8511483106163,8513580576400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23385345414955,23480139037559), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219)⟩,⟨powerIntervalFromScaled (105387690760796119/250000000000000000:ℚ) (2793874959994,2799326878901), powerIntervalFromScaled (19954400846692467/40000000000000000:ℚ) (3582275926388,3587902595733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (30774622105140,30939796723300), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31254868692507,31424938001941)⟩,⟨powerIntervalFromScaled (290119608015421119/250000000000000000:ℚ) (12452907362511,12457090858142), powerIntervalFromScaled (50292889321580467/40000000000000000:ℚ) (14014502421749,14021746677296)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (27682863492012,27817415525713), powerIntervalFromScaled (56014192403/34263296000:ℚ) (28072738192479,28211063912976)⟩,⟨powerIntervalFromScaled (205073747179700871/250000000000000000:ℚ) (7464546358167,7467884187045), powerIntervalFromScaled (7073925600330811/7812500000000000:ℚ) (8636396646290,8638332488877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23742355141351,23840315883219), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24102199193538,24203378297564)⟩,⟨powerIntervalFromScaled (106561038413175871/250000000000000000:ℚ) (2839914788228,2845385447553), powerIntervalFromScaled (1971460606645093/3906250000000000:ℚ) (3644289447536,3649917749060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31254868692507,31424938001941), powerIntervalFromScaled (89078808407/51394944000:ℚ) (31739012006989,31914051655062)⟩,⟨powerIntervalFromScaled (294373877192075871/250000000000000000:ℚ) (12722991587504,12727683958334), powerIntervalFromScaled (19933769547670997/15625000000000000:ℚ) (14318485636652,14326357733963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (56014192403/34263296000:ℚ) (28072738192479,28211063912976), powerIntervalFromScaled (7048248803/4282912000:ℚ) (28465469921638,28607623303773)⟩,⟨powerIntervalFromScaled (827648466340708391/1000000000000000000:ℚ) (7563536753278,7566766442489), powerIntervalFromScaled (3656052776955171/4000000000000000:ℚ) (8757061521034,8758838613497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24102199193538,24203378297564), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165)⟩,⟨powerIntervalFromScaled (430594566446608391/1000000000000000000:ℚ) (2882806360547,2888293451261), powerIntervalFromScaled (2040734877511971/4000000000000000:ℚ) (3702957981153,3708586341155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (31739012006989,31914051655062), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32227054901952,32407140882413)⟩,⟨powerIntervalFromScaled (1194275847791708391/1000000000000000000:ℚ) (12991136244163,12996342537725), powerIntervalFromScaled (5175859808411171/4000000000000000:ℚ) (14620639151422,14629145125453)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (28465469921638,28607623303773), powerIntervalFromScaled (11351557689/6852659200:ℚ) (28861060570233,29007095817285)⟩,⟨powerIntervalFromScaled (834660106666511147/1000000000000000000:ℚ) (7658316353861,7661440648933), powerIntervalFromScaled (922221070773316861/1000000000000000000:ℚ) (8873395150554,8875016787244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24464879602511,24569328555165), powerIntervalFromScaled (158503137431/102789888000:ℚ) (24830398386263,24938168916188)⟩,⟨powerIntervalFromScaled (434601074753811147/1000000000000000000:ℚ) (2922490309467,2927991733167), powerIntervalFromScaled (515328380663616861/1000000000000000000:ℚ) (3758211636476,3763838751706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32227054901952,32407140882413), powerIntervalFromScaled (30126037427/17131648000:ℚ) (32719000212091,32904208863041)⟩,⟨powerIntervalFromScaled (1210818604697911147/1000000000000000000:ℚ) (13257238200730,13262962897089), powerIntervalFromScaled (1311932375348916861/1000000000000000000:ℚ) (14920853047774,14929998319840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (11351557689/6852659200:ℚ) (28861060570233,29007095817285), powerIntervalFromScaled (28564793233/17131648000:ℚ) (29259512017820,29409483560292)⟩,⟨powerIntervalFromScaled (841328987015209759/1000000000000000000:ℚ) (7748815238272,7751837227215), powerIntervalFromScaled (465042529451279091/500000000000000000:ℚ) (8985318210328,8986788086801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (24830398386263,24938168916188), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25198757549956,25309901626587)⟩,⟨powerIntervalFromScaled (438262768618209759/1000000000000000000:ℚ) (2958911638081,2964425490826), powerIntervalFromScaled (260063432766029091/500000000000000000:ℚ) (3809984706761,3815609528238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (32719000212091,32904208863041), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33214850753692,33405258755575)⟩,⟨powerIntervalFromScaled (1227122951201009759/1000000000000000000:ℚ) (13521196692954,13527443712947), powerIntervalFromScaled (664831289215429091/500000000000000000:ℚ) (15219019780581,15228809166441)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (29259512017820,29409483560292), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30065004773089,30223013100825)⟩,⟨powerIntervalFromScaled (813503446498044583/1000000000000000000:ℚ) (7373495098452,7376930624603), powerIntervalFromScaled (978426577050753687/1000000000000000000:ℚ) (9683177201803,9683653822778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25198757549956,25309901626587), powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405)⟩,⟨powerIntervalFromScaled (407427999711644583/1000000000000000000:ℚ) (2656811917463,2662201098854), powerIntervalFromScaled (562330567908753687/1000000000000000000:ℚ) (4275039353247,4280596996167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33214850753692,33405258755575), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34218278705858,34419316810422)⟩,⟨powerIntervalFromScaled (1209037320085244583/1000000000000000000:ℚ) (13228501708200,13234170024337), powerIntervalFromScaled (1398056948010453687/1000000000000000000:ℚ) (16386793886618,16399190679609)⟩⟩])

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30065004773089,30223013100825), powerIntervalFromScaled (1172335571/685265920:ℚ) (30881963005359,31048228537353)⟩,⟨powerIntervalFromScaled (823854512910971231/1000000000000000000:ℚ) (7512411113068,7515696901944), powerIntervalFromScaled (99301044150115469/100000000000000000:ℚ) (9896992722041,9897149388812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (25944004974681,26062053009405), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26700637667778,26825800394100)⟩,⟨powerIntervalFromScaled (411754533070171231/1000000000000000000:ℚ) (2698564855543,2703974268882), powerIntervalFromScaled (57076762717585469/100000000000000000:ℚ) (4370061879077,4375595990010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34218278705858,34419316810422), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35237360929888,35449339917948)⟩,⟨powerIntervalFromScaled (1239181906187871231/1000000000000000000:ℚ) (13717497950951,13724138548441), powerIntervalFromScaled (143312157956065469/100000000000000000:ℚ) (16996160550275,17009969255715)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/685265920:ℚ) (30881963005359,31048228537353), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (416408150267837231/500000000000000000:ℚ) (7633355885627,7636508111201), powerIntervalFromScaled (1006203546521778729/1000000000000000000:ℚ) (10091570428087,10091711277965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26700637667778,26825800394100), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (207341883388787231/500000000000000000:ℚ) (2726952213637,2732374817226), powerIntervalFromScaled (577805042770478729/1000000000000000000:ℚ) (4449834561849,4455346475943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35237360929888,35449339917948), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (634178046494287231/500000000000000000:ℚ) (14196153217121,14203771448567), powerIntervalFromScaled (1467224181180678729/1000000000000000000:ℚ) (17595627460194,17610857871549)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T7Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T7Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T7Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T7Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T7Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T7Pack4Fast.wy smallRowParametersB0T7Pack4Fast.wz smallRowParametersB0T7Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6771090273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3758466273129/8000000000000:ℚ)):ℝ)*|v|^p+(((10787/125000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6740566273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5261414273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-9077/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7149618273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3235194273129/8000000000000:ℚ)):ℝ)*|v|^p+(((99407/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB0T5Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB0T6Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB0T7Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
