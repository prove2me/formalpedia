-- Prove2me | solution 1 for Hlawka310.small_row_band_2_packet_6_7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:04:29.73945+00:00
-- url     : https://prove2.me/submissions/0f1dbd0e-cc70-4461-b291-b5a395975a6a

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

def smallRowParametersB2T6Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(6761197273129/8000000000000:ℚ),(3750293273129/8000000000000:ℚ),(11757/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (228501419646642783/250000000000000000:ℚ) (8760493281816,8762237919970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (220042459864017783/250000000000000000:ℚ) (8287405649389,8289748543387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (228501419646642783/250000000000000000:ℚ) (8760493281816,8762237919970)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568), powerIntervalFromScaled (7463809213/25697472000:ℚ) (718355419936,727291767332)⟩,⟨powerIntervalFromScaled (198884805083326071/250000000000000000:ℚ) (7141737072499,7145355594874), powerIntervalFromScaled (889024301560918553/1000000000000000000:ℚ) (8410392991544,8412584171793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1458077259571,1471317666381)⟩,⟨powerIntervalFromScaled (180284157607101071/250000000000000000:ℚ) (6180800208876,6185276690434), powerIntervalFromScaled (828752584082318553/1000000000000000000:ℚ) (7584833866565,7587989556066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (715910889140,724828426293), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1100577834244,1112039451530)⟩,⟨powerIntervalFromScaled (189266112978376071/250000000000000000:ℚ) (6639265707318,6643358901804), powerIntervalFromScaled (862245703502718553/1000000000000000000:ℚ) (8040227206670,8042866674186)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (718355419936,727291767332), powerIntervalFromScaled (16410832111/51394944000:ℚ) (878957218830,889048872005)⟩,⟨powerIntervalFromScaled (84332272005509091/100000000000000000:ℚ) (7781892307393,7784829520711), powerIntervalFromScaled (890308105690363913/1000000000000000000:ℚ) (8428273011846,8430441909816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1458077259571,1471317666381), powerIntervalFromScaled (437175413/1007744000:ℚ) (1688343195444,1702502180245)⟩,⟨powerIntervalFromScaled (76197738923109091/100000000000000000:ℚ) (6702771097497,6706807369756), powerIntervalFromScaled (816335921726863913/1000000000000000000:ℚ) (7418184615631,7421519068667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1100577834244,1112039451530), powerIntervalFromScaled (497627963/1284873600:ℚ) (1325972476619,1338610002163)⟩,⟨powerIntervalFromScaled (79836660703929091/100000000000000000:ℚ) (7179123146477,7182704179118), powerIntervalFromScaled (852085864259563913/1000000000000000000:ℚ) (7901189773703,7903991066232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (878957218830,889048872005), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830)⟩,⟨powerIntervalFromScaled (170768173393831407/200000000000000000:ℚ) (7925151411291,7927925075460), powerIntervalFromScaled (180039439917339081/200000000000000000:ℚ) (8566409217110,8568404055834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1688343195444,1702502180245), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1936591888796,1951575455489)⟩,⟨powerIntervalFromScaled (153097629260651407/200000000000000000:ℚ) (6748270229110,6752265162105), powerIntervalFromScaled (163851720385059081/200000000000000000:ℚ) (7457304277435,7460597267904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1325972476619,1338610002163), powerIntervalFromScaled (674132563/1606092000:ℚ) (1573752774488,1587474507535)⟩,⟨powerIntervalFromScaled (160379648219731407/200000000000000000:ℚ) (7225909153158,7229442857950), powerIntervalFromScaled (171099134761559081/200000000000000000:ℚ) (7947766332076,7950513820794)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1252195878525,1264470059475)⟩,⟨powerIntervalFromScaled (860269969730583611/1000000000000000000:ℚ) (8013128436641,8015799729782), powerIntervalFromScaled (906025160068307863/1000000000000000000:ℚ) (8648153682866,8650043938902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1936591888796,1951575455489), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2202974625842,2218676367131)⟩,⟨powerIntervalFromScaled (764849338964983611/1000000000000000000:ℚ) (6739983996384,6743986492462), powerIntervalFromScaled (818049852282007863/1000000000000000000:ℚ) (7441117337467,7444427521828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1573752774488,1587474507535), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1844154242151,1858849389986)⟩,⟨powerIntervalFromScaled (800832036679483611/1000000000000000000:ℚ) (7211774140359,7215322192007), powerIntervalFromScaled (854333763712807863/1000000000000000000:ℚ) (7931885276695,7934651156936)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1252195878525,1264470059475), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1356485075081,1369267148452)⟩,⟨powerIntervalFromScaled (873537198355033143/1000000000000000000:ℚ) (8195660361100,8198114645362), powerIntervalFromScaled (56089419361837863/62500000000000000:ℚ) (8527692912474,8529736875865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2202974625842,2218676367131), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2343011323611,2359028529739)⟩,⟨powerIntervalFromScaled (774561060226333143/1000000000000000000:ℚ) (6866310264878,6870195807272), powerIntervalFromScaled (50147052191106613/62500000000000000:ℚ) (7231938547457,7235466119841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1844154242151,1858849389986), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1987907254323,2003041897467)⟩,⟨powerIntervalFromScaled (810159723453533143/1000000000000000000:ℚ) (7335734357761,7339155181524), powerIntervalFromScaled (52389679589175363/62500000000000000:ℚ) (7712896118404,7715910690104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1356485075081,1369267148452), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223)⟩,⟨powerIntervalFromScaled (174725011161412937/200000000000000000:ℚ) (8196873499046,8199326320440), powerIntervalFromScaled (701070133401757/781250000000000:ℚ) (8526840719445,8528885761163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2343011323611,2359028529739), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2487634685154,2503936357218)⟩,⟨powerIntervalFromScaled (154215918921512937/200000000000000000:ℚ) (6820938297705,6824866251251), powerIntervalFromScaled (2495991080941403/3125000000000000:ℚ) (7183762622260,7187338982117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1987907254323,2003041897467), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2137397030743,2152936797098)⟩,⟨powerIntervalFromScaled (161235910123912937/200000000000000000:ℚ) (7282757075793,7286232661771), powerIntervalFromScaled (2606961102593903/3125000000000000:ℚ) (7658691759119,7661766454341)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1578392899837,1592133083895)⟩,⟨powerIntervalFromScaled (872697365909691117/1000000000000000000:ℚ) (8184066838124,8186535088880), powerIntervalFromScaled (448147782482927073/500000000000000000:ℚ) (8511823128156,8513887151446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2487634685154,2503936357218), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2636861510021,2653415249892)⟩,⟨powerIntervalFromScaled (766569149309991117/1000000000000000000:ℚ) (6762299794462,6766281887404), powerIntervalFromScaled (397026570189277073/500000000000000000:ℚ) (7122111979249,7125750063475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2137397030743,2152936797098), powerIntervalFromScaled (6435012689/12848736000:ℚ) (2292649018665,2308557433978)⟩,⟨powerIntervalFromScaled (801054930901391117/1000000000000000000:ℚ) (7214728386849,7218273443415), powerIntervalFromScaled (414538452909827073/500000000000000000:ℚ) (7589202605039,7592353533658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1578392899837,1592133083895), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749)⟩,⟨powerIntervalFromScaled (435377802065222933/500000000000000000:ℚ) (8157281808485,8159782232200), powerIntervalFromScaled (894209786857597991/1000000000000000000:ℚ) (8482687817252,8484788552663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2636861510021,2653415249892), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2790708197180,2807480236697)⟩,⟨powerIntervalFromScaled (380515780517822933/500000000000000000:ℚ) (6690530119845,6694577434787), powerIntervalFromScaled (788362925839197991/1000000000000000000:ℚ) (7047127556883,7050839633256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435012689/12848736000:ℚ) (2292649018665,2308557433978), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2453687934637,2469926475271)⟩,⟨powerIntervalFromScaled (397393468589122933/500000000000000000:ℚ) (7131800297712,7135428734986), powerIntervalFromScaled (822784174974797991/1000000000000000000:ℚ) (7504581236389,7507823706935)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788)⟩,⟨powerIntervalFromScaled (85509432930065097/100000000000000000:ℚ) (7942279580845,7945033429054), powerIntervalFromScaled (899227206746634071/1000000000000000000:ℚ) (8552828021127,8554840122175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2790708197180,2807480236697), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3112324869752,3129426861862)⟩,⟨powerIntervalFromScaled (73814076539325097/100000000000000000:ℚ) (6396474839516,6400777159137), powerIntervalFromScaled (789761661790934071/1000000000000000000:ℚ) (7065536211372,7069230233289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2453687934637,2469926475271), powerIntervalFromScaled (882523/1606092:ℚ) (2793222021533,2809997290787)⟩,⟨powerIntervalFromScaled (77008372250075097/100000000000000000:ℚ) (6807977406261,6811917391731), powerIntervalFromScaled (823463688045234071/1000000000000000000:ℚ) (7513704319948,7516936989995)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2211851662906,2227574618101)⟩,⟨powerIntervalFromScaled (211313349839652167/250000000000000000:ℚ) (7808125710190,7811033268966), powerIntervalFromScaled (444457214388984799/500000000000000000:ℚ) (8408863317648,8411056401542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3112324869752,3129426861862), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3452608606329,3469889710467)⟩,⟨powerIntervalFromScaled (180255472530502167/250000000000000000:ℚ) (6179352952108,6183830564570), powerIntervalFromScaled (386085111785284799/500000000000000000:ℚ) (6835141474275,6839056200137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2793222021533,2809997290787), powerIntervalFromScaled (3738482437/6424368000:ℚ) (3156183975635,3173318482308)⟩,⟨powerIntervalFromScaled (187669753234477167/250000000000000000:ℚ) (6557016710178,6561182268852), powerIntervalFromScaled (402040254196234799/500000000000000000:ℚ) (7254867811391,7258371993801)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2211851662906,2227574618101), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558)⟩,⟨powerIntervalFromScaled (831382359152782431/1000000000000000000:ℚ) (7620281172459,7623398123888), powerIntervalFromScaled (874612783529191743/1000000000000000000:ℚ) (8210516028344,8212952380248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3452608606329,3469889710467), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3811678037308,3828977376577)⟩,⟨powerIntervalFromScaled (699826742350882431/1000000000000000000:ℚ) (5913884814670,5918561121025), powerIntervalFromScaled (750537089186891743/1000000000000000000:ℚ) (6555192367307,6559359513559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3738482437/6424368000:ℚ) (3156183975635,3173318482308), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3542749218153,3560050705061)⟩,⟨powerIntervalFromScaled (726719409502482431/1000000000000000000:ℚ) (6251348660336,6255769398924), powerIntervalFromScaled (780179552256291743/1000000000000000000:ℚ) (6939735893929,6943551848577)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607)⟩,⟨powerIntervalFromScaled (156249988645226319/200000000000000000:ℚ) (6953752730872,6957555268193), powerIntervalFromScaled (864533305208774469/1000000000000000000:ℚ) (8071640101810,8074242505296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3811678037308,3828977376577), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4586624840599,4603439634034)⟩,⟨powerIntervalFromScaled (126983125516686319/200000000000000000:ℚ) (5124571230549,5129729072760), powerIntervalFromScaled (733075733399374469/1000000000000000000:ℚ) (6331983980639,6336339540961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3542749218153,3560050705061), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4387350467370,4404353097024)⟩,⟨powerIntervalFromScaled (130964856256886319/200000000000000000:ℚ) (5362794782970,5367825365011), powerIntervalFromScaled (759968615314874469/1000000000000000000:ℚ) (6676781960358,6680841637476)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (407695684193712769/500000000000000000:ℚ) (7405556010188,7408903782034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4586624840599,4603439634034), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (334513757970162769/500000000000000000:ℚ) (5534854830563,5539783555549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4387350467370,4404353097024), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (344477476631612769/500000000000000000:ℚ) (5779173663854,5783943992361)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8476801223295,8483380337315)⟩,⟨powerIntervalFromScaled (558703932537/2000000000000:ℚ) (1530743943571,1535073136907), powerIntervalFromScaled (181849297425372833/250000000000000000:ℚ) (6259931086507,6264344961857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036)⟩,⟨powerIntervalFromScaled (102194390241/2500000000000:ℚ) (90474899306,91117759655), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (429021187/401523000:ℚ) (11507707715340,11515333117448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8476801223295,8483380337315), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (134857870150998929/250000000000000000:ℚ) (4031727217491,4037241972782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (479295759864434071/1000000000000000000:ℚ) (3388011701260,3393534114067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11507707715340,11515333117448), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (643242484630934071/1000000000000000000:ℚ) (5223786734146,5228893555457)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16644332811793,16684381069850)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (70779614989467783/250000000000000000:ℚ) (1561214640254,1565583575132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19982474447839,20047832411693)⟩,⟨powerIntervalFromScaled (117819895280550969/1000000000000000000:ℚ) (429649404026,431689059208), powerIntervalFromScaled (154865898535542783/250000000000000000:ℚ) (4942082916952,4947327016616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22233017525794,22316968235672)⟩,⟨powerIntervalFromScaled (280569999644750969/1000000000000000000:ℚ) (1540576688542,1544918805284), powerIntervalFromScaled (211594294135017783/250000000000000000:ℚ) (7823408229020,7826298451165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16644332811793,16684381069850), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (465561194105542599/1000000000000000000:ℚ) (3246101115595,3251601568192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19982474447839,20047832411693), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23675407896100,23771852351622)⟩,⟨powerIntervalFromScaled (64439060989801279/250000000000000000:ℚ) (1359808283896,1363897038458), powerIntervalFromScaled (835100560021642599/1000000000000000000:ℚ) (7670489905275,7673551562938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22233017525794,22316968235672), powerIntervalFromScaled (79676453/50190375:ℚ) (26638161606448,26761555001313)⟩,⟨powerIntervalFromScaled (120702637938676279/250000000000000000:ℚ) (3424639361574,3430165974580), powerIntervalFromScaled (1134070824990742599/1000000000000000000:ℚ) (12030753918731,12034106394724)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21817335108137,21897766654705)⟩,⟨powerIntervalFromScaled (36816460533056493/250000000000000000:ℚ) (596619330125,599155562695), powerIntervalFromScaled (225522925234694931/500000000000000000:ℚ) (3098255608019,3103723241552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23675407896100,23771852351622), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25646260991610,25760448283865)⟩,⟨powerIntervalFromScaled (128429824151881493/250000000000000000:ℚ) (3752112248379,3757650924546), powerIntervalFromScaled (418657006692694931/500000000000000000:ℚ) (7700429416998,7703457867621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26638161606448,26761555001313), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28998914834469,29144914961863)⟩,⟨powerIntervalFromScaled (202498666910581493/250000000000000000:ℚ) (7333534970877,7336958079601), powerIntervalFromScaled (587880340592594931/500000000000000000:ℚ) (12686228112918,12690777814127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21817335108137,21897766654705), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442)⟩,⟨powerIntervalFromScaled (204380324781944223/1000000000000000000:ℚ) (966439122600,969843291659), powerIntervalFromScaled (528003257418959363/1000000000000000000:ℚ) (3906652753415,3912181941168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25646260991610,25760448283865), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27700545115321,27833993700253)⟩,⟨powerIntervalFromScaled (587272913129244223/1000000000000000000:ℚ) (4568800770644,4574189311363), powerIntervalFromScaled (931084047600059363/1000000000000000000:ℚ) (9002455884995,9003879566800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28998914834469,29144914961863), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31465807133961,31636408376245)⟩,⟨powerIntervalFromScaled (922538297415144223/1000000000000000000:ℚ) (8881117451831,8882703323835), powerIntervalFromScaled (1311325515199259363/1000000000000000000:ℚ) (14892707594518,14901649281827)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24682157668585,24787571847221)⟩,⟨powerIntervalFromScaled (65534695539939813/200000000000000000:ℚ) (1935868536981,1940657694694), powerIntervalFromScaled (251268904305542781/500000000000000000:ℚ) (3632541636153,3638081100592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27700545115321,27833993700253), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28759088248510,28902748710461)⟩,⟨powerIntervalFromScaled (145416245530399813/200000000000000000:ℚ) (6255929731439,6260346808816), powerIntervalFromScaled (457027747467542781/500000000000000000:ℚ) (8761195991395,8762939711834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31465807133961,31636408376245), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32739209747210,32922875465231)⟩,⟨powerIntervalFromScaled (220721485903199813/200000000000000000:ℚ) (11558869856326,11561393657018), powerIntervalFromScaled (658034085206042781/500000000000000000:ℚ) (14971924478814,14981033499438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24682157668585,24787571847221), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233)⟩,⟨powerIntervalFromScaled (178519143882413277/500000000000000000:ℚ) (2196499971707,2201515438095), powerIntervalFromScaled (537241841144782257/1000000000000000000:ℚ) (4007665316912,4013183307933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28759088248510,28902748710461), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29838625022615,29992891016566)⟩,⟨powerIntervalFromScaled (382365672878663277/500000000000000000:ℚ) (6738453815021,6742457706065), powerIntervalFromScaled (957216379978082257/1000000000000000000:ℚ) (9376756364717,9377664386081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32739209747210,32922875465231), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34039330248379,34236578079806)⟩,⟨powerIntervalFromScaled (581371747813663277/500000000000000000:ℚ) (12480372348007,12484540417381), powerIntervalFromScaled (1381585086302082257/1000000000000000000:ℚ) (16079873587948,16091387853105)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26696022718020,26819958630366)⟩,⟨powerIntervalFromScaled (12059054376677161/31250000000000000:ℚ) (2462627463731,2467825879972), powerIntervalFromScaled (571452907439743939/1000000000000000000:ℚ) (4388828211035,4394270218603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29838625022615,29992891016566), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30939199274688,31104469003384)⟩,⟨powerIntervalFromScaled (25058943587708411/31250000000000000:ℚ) (7225749402073,7229283269243), powerIntervalFromScaled (999903944741543939/1000000000000000000:ℚ) (9998586388598,9998588515590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34039330248379,34236578079806), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35366227600438,35577581340022)⟩,⟨powerIntervalFromScaled (38186147418220911/31250000000000000:ℚ) (13425395906025,13431356939361), powerIntervalFromScaled (1447215178405343939/1000000000000000000:ℚ) (17214751798767,17228849339948)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26696022718020,26819958630366), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (207111135900887231/500000000000000000:ℚ) (2733274093246,2738614093620), powerIntervalFromScaled (302582256819175983/500000000000000000:ℚ) (4775112116118,4780426266854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30939199274688,31104469003384), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (419269963734287231/500000000000000000:ℚ) (7717027397597,7720037363344), powerIntervalFromScaled (521055697580475983/500000000000000000:ℚ) (10624892420554,10625863021440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35366227600438,35577581340022), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (640621380021787231/500000000000000000:ℚ) (14393373971198,14401275681518), powerIntervalFromScaled (756476647930725983/500000000000000000:ℚ) (18375985917326,18392843734283)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T6Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T6Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (1017471559/3212184000:ℚ) (864047404631,874038074064)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (253378212868894931/500000000000000000:ℚ) (3677508068672,3683047921189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (461763727/1070728000:ℚ) (1667237979629,1681319261646)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2183070521722,2198724084242)⟩,⟨powerIntervalFromScaled (73754097687776279/250000000000000000:ℚ) (1658721877060,1663212048029), powerIntervalFromScaled (569262816408242599/1000000000000000000:ℚ) (4364096393298,4369544890644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (864047404631,874038074064), powerIntervalFromScaled (536919011/1284873600:ℚ) (1558953065093,1572615516737)⟩,⟨powerIntervalFromScaled (89406811875401279/250000000000000000:ℚ) (2201834421478,2206854013380), powerIntervalFromScaled (626890584396342599/1000000000000000000:ℚ) (5029530853966,5034734861405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1667237979629,1681319261646), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2611320652931,2627834131292)⟩,⟨powerIntervalFromScaled (63026346511526279/250000000000000000:ℚ) (1316162586242,1320184910742), powerIntervalFromScaled (546571526896542599/1000000000000000000:ℚ) (4110508877618,4116011533726)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2183070521722,2198724084242), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2616175410755,2632696632018)⟩,⟨powerIntervalFromScaled (448073407405650969/1000000000000000000:ℚ) (3068253449111,3073713142677), powerIntervalFromScaled (578289404746597619/1000000000000000000:ℚ) (4466317488192,4471737809960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1558953065093,1572615516737), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1988336619350,2003472500040)⟩,⟨powerIntervalFromScaled (510995820603450969/1000000000000000000:ℚ) (3722874201337,3728413606977), powerIntervalFromScaled (640701150409497619/1000000000000000000:ℚ) (5193441807636,5198564536980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2611320652931,2627834131292), powerIntervalFromScaled (499341369/856582400:ℚ) (3168024223764,3185167015572)⟩,⟨powerIntervalFromScaled (392826369050250969/1000000000000000000:ℚ) (2528051034223,2533287603278), powerIntervalFromScaled (535464391625697619/1000000000000000000:ℚ) (3988166942048,3993687395745)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2616175410755,2632696632018), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938)⟩,⟨powerIntervalFromScaled (15120982960656033/31250000000000000:ℚ) (3435719812142,3441247579334), powerIntervalFromScaled (152110702974342783/250000000000000000:ℚ) (4813230221537,4818529142859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1988336619350,2003472500040), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (17053484775043533/31250000000000000:ℚ) (4100993815081,4106498053989), powerIntervalFromScaled (167806672759467783/250000000000000000:ℚ) (5561651274558,5566563406090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3168024223764,3185167015572), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036)⟩,⟨powerIntervalFromScaled (12960841063474783/31250000000000000:ℚ) (2738370468529,2743712734769), powerIntervalFromScaled (138314482649117783/250000000000000000:ℚ) (4184726744500,4190215923339)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3344304491537,3361546461102)⟩,⟨powerIntervalFromScaled (133028437739076071/250000000000000000:ℚ) (3951493877537,3957018573966), powerIntervalFromScaled (37127719702565099/62500000000000000:ℚ) (4646530145082,4651892270831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2737177577194,2753878298688)⟩,⟨powerIntervalFromScaled (148220141799426071/250000000000000000:ℚ) (4633149134681,4638515948026), powerIntervalFromScaled (40987663392058849/62500000000000000:ℚ) (5374590512296,5379614373519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3782086529919,3799390585036), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4110823991097,4128016484484)⟩,⟨powerIntervalFromScaled (113866687154526071/250000000000000000:ℚ) (3143050331030,3148529006762), powerIntervalFromScaled (32808803847777599/62500000000000000:ℚ) (3873352067698,3878884090256)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3344304491537,3361546461102), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222)⟩,⟨powerIntervalFromScaled (33680973404754647/62500000000000000:ℚ) (4025833890744,4031349458569), powerIntervalFromScaled (599406343263018553/1000000000000000000:ℚ) (4708395191544,4713734894018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2737177577194,2753878298688), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3015099188139,3032118688217)⟩,⟨powerIntervalFromScaled (37389367061035897/62500000000000000:ℚ) (4694801102360,4700145837457), powerIntervalFromScaled (660119034697318553/1000000000000000000:ℚ) (5426732499407,5431726186579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4110823991097,4128016484484), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4454131791528,4471076109405)⟩,⟨powerIntervalFromScaled (28395883178610897/62500000000000000:ℚ) (3131554460515,3137030394646), powerIntervalFromScaled (522754393307018553/1000000000000000000:ℚ) (3849632249788,3855166029072)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (27/64:ℚ) (1590894839442,1604684416799)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3744067628595,3761376146195)⟩,⟨powerIntervalFromScaled (55608999263609091/100000000000000000:ℚ) (4216290195560,4221773040532), powerIntervalFromScaled (293735582157432551/500000000000000000:ℚ) (4571070799358,4576458596682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3015099188139,3032118688217), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3159416310575,3176553099728)⟩,⟨powerIntervalFromScaled (61457229728279091/100000000000000000:ℚ) (4884760256707,4890029376777), powerIntervalFromScaled (323388230518532551/500000000000000000:ℚ) (5266078413297,5271162621728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4454131791528,4471076109405), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4631272008222,4648039084995)⟩,⟨powerIntervalFromScaled (46742369875609091/100000000000000000:ℚ) (3265230925622,3270734874171), powerIntervalFromScaled (251436600349082551/500000000000000000:ℚ) (3636110103696,3641649629395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1590894839442,1604684416799), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3744067628595,3761376146195), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162)⟩,⟨powerIntervalFromScaled (556737753085793569/1000000000000000000:ℚ) (4223520188080,4229001532065), powerIntervalFromScaled (587736884824463913/1000000000000000000:ℚ) (4574113936513,4579500734604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3159416310575,3176553099728), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3307317997281,3324542855012)⟩,⟨powerIntervalFromScaled (614277057500793569/1000000000000000000:ℚ) (4881307112865,4886577707983), powerIntervalFromScaled (646202016626463913/1000000000000000000:ℚ) (5259196505332,5264284428347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4631272008222,4648039084995), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4812081447955,4828634844115)⟩,⟨powerIntervalFromScaled (463867858590493569/1000000000000000000:ℚ) (3228740142201,3234237275261), powerIntervalFromScaled (499016446861763913/1000000000000000000:ℚ) (3595143322231,3600681826330)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4023911946720,4041146354523)⟩,⟨powerIntervalFromScaled (111306211279971407/200000000000000000:ℚ) (4221212707170,4226694532226), powerIntervalFromScaled (587146270480771391/1000000000000000000:ℚ) (4567350867879,4572739882527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3307317997281,3324542855012), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3458814271993,3476097130342)⟩,⟨powerIntervalFromScaled (122607195763591407/200000000000000000:ℚ) (4866799938892,4872076690734), powerIntervalFromScaled (644679695731771391/1000000000000000000:ℚ) (5240972888986,5246070582931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4812081447955,4828634844115), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4996568697774,5012871233851)⟩,⟨powerIntervalFromScaled (91871713693411407/200000000000000000:ℚ) (3182654339473,3188141977074), powerIntervalFromScaled (494203350664371391/1000000000000000000:ℚ) (3544227369357,3549763623730)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4023911946720,4041146354523), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533)⟩,⟨powerIntervalFromScaled (555472032112069759/1000000000000000000:ℚ) (4209396517154,4214880775920), powerIntervalFromScaled (117140345359539081/200000000000000000:ℚ) (4550823058403,4556217426508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3458814271993,3476097130342), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3613914974787,3631224931947)⟩,⟨powerIntervalFromScaled (610850824370669759/1000000000000000000:ℚ) (4841290969303,4846578389082), powerIntervalFromScaled (128442298854079081/200000000000000000:ℚ) (5211469312563,5216582623215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4996568697774,5012871233851), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5184742212603,5200755979171)⟩,⟨powerIntervalFromScaled (453897719648269759/1000000000000000000:ℚ) (3127128568429,3132603430125), powerIntervalFromScaled (97687210338459081/200000000000000000:ℚ) (3483524720478,3489056852902)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4314479848406,4331540663786)⟩,⟨powerIntervalFromScaled (553562909299483611/1000000000000000000:ℚ) (4188122091430,4193610606065), powerIntervalFromScaled (116681154844781793/200000000000000000:ℚ) (4524593371292,4529996049861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3613914974787,3631224931947), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3772629769170,3789935102608)⟩,⟨powerIntervalFromScaled (607723465417283611/1000000000000000000:ℚ) (4804857771086,4810160076512), powerIntervalFromScaled (127759906559601793/200000000000000000:ℚ) (5170772543882,5175906983438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5184742212603,5200755979171), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5376610319539,5392296686921)⟩,⟨powerIntervalFromScaled (447487306985983611/1000000000000000000:ℚ) (3062348736094,3067806815130), powerIntervalFromScaled (96343361803281793/200000000000000000:ℚ) (3413227938283,3418753306231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4314479848406,4331540663786), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593)⟩,⟨powerIntervalFromScaled (550806023379031331/1000000000000000000:ℚ) (4157461606959,4162955968892), powerIntervalFromScaled (580261056321007863/1000000000000000000:ℚ) (4488746086515,4494159752545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3772629769170,3789935102608), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3934968148748,3952236327862)⟩,⟨powerIntervalFromScaled (603655887752131331/1000000000000000000:ℚ) (4757603376822,4762924369687), powerIntervalFromScaled (634446064244607863/1000000000000000000:ℚ) (5118994512811,5124155137573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5376610319539,5392296686921), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5572181221933,5587500849617)⟩,⟨powerIntervalFromScaled (440129435576631331/1000000000000000000:ℚ) (2988532403334,2993968841683), powerIntervalFromScaled (474048009207707863/1000000000000000000:ℚ) (3333560415301,3339075480587)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4615817070576,4632600894241)⟩,⟨powerIntervalFromScaled (547203823776133143/1000000000000000000:ℚ) (4117509018991,4123010489487), powerIntervalFromScaled (36016896814200363/62500000000000000:ℚ) (4443386994447,4448813945722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3934968148748,3952236327862), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4100939443525,4118137141865)⟩,⟨powerIntervalFromScaled (598650199013733143/1000000000000000000:ℚ) (4699656514288,4704999458668), powerIntervalFromScaled (39322092672944113/62500000000000000:ℚ) (5056272544383,5061463833128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5572181221933,5587500849617), powerIntervalFromScaled (2647017413/3426329600:ℚ) (5771463003279,5786375849050)⟩,⟨powerIntervalFromScaled (431826328295233143/1000000000000000000:ℚ) (2905929785435,2911338749815), powerIntervalFromScaled (29089510965537863/62500000000000000:ℚ) (3244777298051,3250277502456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4615817070576,4632600894241), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157)⟩,⟨powerIntervalFromScaled (108551776522732937/200000000000000000:ℚ) (4068380217666,4073889629233), powerIntervalFromScaled (3571478570029681/6250000000000000:ℚ) (4388643566732,4394085623530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4100939443525,4118137141865), powerIntervalFromScaled (574496653/856582400:ℚ) (4270552825841,4287645932914)⟩,⟨powerIntervalFromScaled (118541727407592937/200000000000000000:ℚ) (4631171936701,4636539437767), powerIntervalFromScaled (973319271734139/1562500000000000:ℚ) (4982769686570,4987995419619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2647017413/3426329600:ℚ) (5771463003279,5786375849050), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5974463630911,5988928959730)⟩,⟨powerIntervalFromScaled (84516066871272937/200000000000000000:ℚ) (2814824981603,2820199540663), powerIntervalFromScaled (1424599931045153/3125000000000000:ℚ) (3147166615261,3152646257268)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492)⟩,⟨powerIntervalFromScaled (521482827949991117/1000000000000000000:ℚ) (3835859214969,3841393913474), powerIntervalFromScaled (574995264653697991/1000000000000000000:ℚ) (4428925314796,4434356355655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4270552825841,4287645932914), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4620741787552,4637520301125)⟩,⟨powerIntervalFromScaled (568158644186691117/1000000000000000000:ℚ) (4351644417164,4357096102254), powerIntervalFromScaled (624993794257197991/1000000000000000000:ℚ) (5007150675133,5012365162544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5974463630911,5988928959730), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6391652734619,6405098095961)⟩,⟨powerIntervalFromScaled (391400864703091117/1000000000000000000:ℚ) (2514561393241,2519790306412), powerIntervalFromScaled (454602713750197991/1000000000000000000:ℚ) (3134279308167,3139755897869)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003)⟩,⟨powerIntervalFromScaled (50786555627915097/100000000000000000:ℚ) (3689359745642,3694899562258), powerIntervalFromScaled (560021247924834071/1000000000000000000:ℚ) (4260229988358,4265703424573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4620741787552,4637520301125), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405)⟩,⟨powerIntervalFromScaled (55089107023895097/100000000000000000:ℚ) (4158406368917,4163900555740), powerIntervalFromScaled (606758302753734071/1000000000000000000:ℚ) (4793631616215,4798938424753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6391652734619,6405098095961), powerIntervalFromScaled (536919011/642436800:ℚ) (6823810078777,6836064429544)⟩,⟨powerIntervalFromScaled (36747700862505097/100000000000000000:ℚ) (2291659370505,2296745544164), powerIntervalFromScaled (429667208047034071/1000000000000000000:ℚ) (2884571879442,2889973168996)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298)⟩,⟨powerIntervalFromScaled (95698162059727167/250000000000000000:ℚ) (2433594973902,2438775625114), powerIntervalFromScaled (572587053261774469/1000000000000000000:ℚ) (4401653257073,4407091816647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6593142113281,6606048657706)⟩,⟨powerIntervalFromScaled (101851498849527167/250000000000000000:ℚ) (2667338193364,2672647578896), powerIntervalFromScaled (615682990581074469/1000000000000000000:ℚ) (4897758006542,4903021541582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6823810078777,6836064429544), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8703296954170,8708973647616)⟩,⟨powerIntervalFromScaled (49278374101777167/250000000000000000:ℚ) (916295175693,919596442377), powerIntervalFromScaled (431862529252474469/1000000000000000000:ℚ) (2906288313678,2911697404872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (221846256684712769/500000000000000000:ℚ) (3024206158927,3029653394263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6593142113281,6606048657706), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (234187894336062769/500000000000000000:ℚ) (3275023759366,3280529432207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8703296954170,8708973647616), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (31280378334798363/1000000000000000000:ℚ) (61023152151,61493176197), powerIntervalFromScaled (128680152291612769/500000000000000000:ℚ) (1356735312593,1360819459893)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15784714908876,15818737575212)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1135459393803/2500000000000:ℚ) (3130029213196,3135504778809)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835), powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (246226186457634071/1000000000000000000:ℚ) (1271240579674,1275192252477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15425762236230,15457333919105)⟩,⟨powerIntervalFromScaled (16764420874783611/1000000000000000000:ℚ) (24368903441,24590545268), powerIntervalFromScaled (359185873419434071/1000000000000000000:ℚ) (2215971527603,2221001958739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15784714908876,15818737575212), powerIntervalFromScaled (574496653/428291200:ℚ) (18638137253853,18692956232884)⟩,⟨powerIntervalFromScaled (309808466565683611/1000000000000000000:ℚ) (1782555019856,1787186768386), powerIntervalFromScaled (682748104797334071/1000000000000000000:ℚ) (5702712736885,5707534337873)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15438145016422,15469800595436)⟩,⟨powerIntervalFromScaled (10720437216159091/100000000000000000:ℚ) (373908693450,375762296060), powerIntervalFromScaled (55938596202659081/200000000000000000:ℚ) (1533494798579,1537827616990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15425762236230,15457333919105), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16804660818443,16845856585440)⟩,⟨powerIntervalFromScaled (21942383087859091/100000000000000000:ℚ) (1072923113234,1076533026415), powerIntervalFromScaled (83459716002739081/200000000000000000:ℚ) (2763200692179,2768553794259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18638137253853,18692956232884), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20159019947610,20225794533091)⟩,⟨powerIntervalFromScaled (54066133264089091/100000000000000000:ℚ) (4045262266108,4050775106236), powerIntervalFromScaled (151058474955759081/200000000000000000:ℚ) (6616407159854,6620520620237)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15438145016422,15469800595436), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16022613784158,16058282277648)⟩,⟨powerIntervalFromScaled (11867265215029647/62500000000000000:ℚ) (867214616183,870411155140), powerIntervalFromScaled (284285020181518553/1000000000000000000:ℚ) (1570691006966,1575072117942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16804660818443,16845856585440), powerIntervalFromScaled (6695239603/5139494400:ℚ) (17517532839275,17563917867357)⟩,⟨powerIntervalFromScaled (20407988977660897/62500000000000000:ℚ) (1925915667451,1930695177774), powerIntervalFromScaled (434848579152418553/1000000000000000000:ℚ) (2935910407499,2941329746966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20159019947610,20225794533091), powerIntervalFromScaled (12139584997/8565824000:ℚ) (20943128145483,21016282471755)⟩,⟨powerIntervalFromScaled (41372733534954647/62500000000000000:ℚ) (5449065500004,5454046032402), powerIntervalFromScaled (780085039592218553/1000000000000000000:ℚ) (6938498680263,6942315817165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16022613784158,16058282277648), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555)⟩,⟨powerIntervalFromScaled (53787443870576071/250000000000000000:ℚ) (1042307919122,1045860384193), powerIntervalFromScaled (19600799556990099/62500000000000000:ℚ) (1814862227064,1819528742739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6695239603/5139494400:ℚ) (17517532839275,17563917867357), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (91160420248501071/250000000000000000:ℚ) (2265684716102,2270752190610), powerIntervalFromScaled (29847469854896349/62500000000000000:ℚ) (3369964954993,3375485079583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (20943128145483,21016282471755), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440)⟩,⟨powerIntervalFromScaled (176800302903701071/250000000000000000:ℚ) (6005825522390,6010435002579), powerIntervalFromScaled (51878511106271349/62500000000000000:ℚ) (7602398665240,7605535190358)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17226032172324,17270278274808)⟩,⟨powerIntervalFromScaled (239165824409901103/1000000000000000000:ℚ) (1217959000222,1221823764342), powerIntervalFromScaled (85427045113417783/250000000000000000:ℚ) (2059119239997,2064021599644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (11591833963/8565824000:ℚ) (18990306344743,19047842909817)⟩,⟨powerIntervalFromScaled (401915928774101103/1000000000000000000:ℚ) (2614607773427,2619890912492), powerIntervalFromScaled (129866160988642783/250000000000000000:ℚ) (3814031650421,3819567653197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440), powerIntervalFromScaled (443741869/302323200:ℚ) (22558848974589,22645584054345)⟩,⟨powerIntervalFromScaled (751614994826501103/1000000000000000000:ℚ) (6569052257910,6573207323905), powerIntervalFromScaled (219809689601842783/250000000000000000:ℚ) (8274506830400,8276865477789)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17226032172324,17270278274808), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144)⟩,⟨powerIntervalFromScaled (8184662180224783/31250000000000000:ℚ) (1392174060422,1396310709458), powerIntervalFromScaled (92138377869703889/250000000000000000:ℚ) (2301546121810,2306639296178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (18990306344743,19047842909817), powerIntervalFromScaled (1041916289/755808000:ℚ) (19750279574328,19813785681524)⟩,⟨powerIntervalFromScaled (6849009484517079/15625000000000000:ℚ) (2970633875178,2976064655376), powerIntervalFromScaled (140136906729203889/250000000000000000:ℚ) (4266124421818,4271596543847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22558848974589,22645584054345), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23390528312823,23484471222066)⟩,⟨powerIntervalFromScaled (6212428671825727/7812500000000000:ℚ) (7137135223368,7140758340047), powerIntervalFromScaled (231904045242753889/250000000000000000:ℚ) (8953153115073,8954642997029)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18158859426869,18210030891088)⟩,⟨powerIntervalFromScaled (75973311946906509/250000000000000000:ℚ) (1732692701876,1737269054392), powerIntervalFromScaled (362219546027597619/1000000000000000000:ℚ) (2243570653921,2248621855315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19750279574328,19813785681524), powerIntervalFromScaled (23833319863/17131648000:ℚ) (20136178211885,20202769097202)⟩,⟨powerIntervalFromScaled (123604576942131509/250000000000000000:ℚ) (3546496350943,3552032728887), powerIntervalFromScaled (561493366638997619/1000000000000000000:ℚ) (4276721450026,4282191178605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23390528312823,23484471222066), powerIntervalFromScaled (77385073541/51394944000:ℚ) (23812337055884,23909989711868)⟩,⟨powerIntervalFromScaled (214610795404506509/250000000000000000:ℚ) (7988098681061,7990799247559), powerIntervalFromScaled (932215428105597619/1000000000000000000:ℚ) (9018559521476,9019961492478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3112478267290,3129580378156), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18158859426869,18210030891088), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426)⟩,⟨powerIntervalFromScaled (491794639481747/1562500000000000:ℚ) (1824543489786,1829220254466), powerIntervalFromScaled (37423463251857399/100000000000000000:ℚ) (2353947617839,2359076835935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23833319863/17131648000:ℚ) (20136178211885,20202769097202), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20526023970959,20595766892988)⟩,⟨powerIntervalFromScaled (800750699640497/1562500000000000:ℚ) (3738803420435,3744342471320), powerIntervalFromScaled (58089562757477399/100000000000000000:ℚ) (4495972332177,4501383817854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (23812337055884,23909989711868), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24238130563922,24339564073513)⟩,⟨powerIntervalFromScaled (5500602076061363/6250000000000000:ℚ) (8286387075162,8288731214248), powerIntervalFromScaled (95527534562727399/100000000000000000:ℚ) (9348786740069,9349734081689)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18795198695955,18851225799855)⟩,⟨powerIntervalFromScaled (162639505714418597/500000000000000000:ℚ) (1915085360532,1919854284926), powerIntervalFromScaled (385926910816945117/1000000000000000000:ℚ) (2462976576364,2468175203080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20526023970959,20595766892988), powerIntervalFromScaled (72799263463/51394944000:ℚ) (20919821138142,20992783792030)⟩,⟨powerIntervalFromScaled (265161618092118597/500000000000000000:ℚ) (3931941099491,3937467848995), powerIntervalFromScaled (600082710034445117/1000000000000000000:ℚ) (4716216296432,4721553076715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24238130563922,24339564073513), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24667912836504,24773198717369)⟩,⟨powerIntervalFromScaled (450766947740268597/500000000000000000:ℚ) (8585136058595,8587107041582), powerIntervalFromScaled (978124202568345117/1000000000000000000:ℚ) (9679721797120,9680195947484)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3481803587130,3499092489174), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18795198695955,18851225799855), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106)⟩,⟨powerIntervalFromScaled (335482940202950969/1000000000000000000:ℚ) (2004149350617,2009002635837), powerIntervalFromScaled (39729454729353703/100000000000000000:ℚ) (2570483240096,2575743187116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (20919821138142,20992783792030), powerIntervalFromScaled (122414859/85658240:ℚ) (21317573966191,21393824480622)⟩,⟨powerIntervalFromScaled (547945184421650969/1000000000000000000:ℚ) (4125721462831,4131221519565), powerIntervalFromScaled (61905293934513703/100000000000000000:ℚ) (4937262085383,4942508327939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24667912836504,24773198717369), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25101687844005,25210898021977)⟩,⟨powerIntervalFromScaled (922754354257850969/1000000000000000000:ℚ) (8884178667691,8885760478331), powerIntervalFromScaled (100076029348063703/100000000000000000:ℚ) (10011174381463,10011191230933)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (81/128:ℚ) (3773252381826,3790557634521)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19280057817364,19339853615594)⟩,⟨powerIntervalFromScaled (356623921730201351/1000000000000000000:ℚ) (2192749374909,2197761929013), powerIntervalFromScaled (391900686418842599/1000000000000000000:ℚ) (2519288605126,2524520213540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21317573966191,21393824480622), powerIntervalFromScaled (147547482737/102789888000:ℚ) (21517935072915,21595855200539)⟩,⟨powerIntervalFromScaled (576610002731801351/1000000000000000000:ℚ) (4447241807444,4452667656665), powerIntervalFromScaled (617500844913342599/1000000000000000000:ℚ) (4919055090598,4924309362364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25101687844005,25210898021977), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25320073856220,25431273281773)⟩,⟨powerIntervalFromScaled (955021390513201351/1000000000000000000:ℚ) (9345129317440,9346081791449), powerIntervalFromScaled (1001042653036742599/1000000000000000000:ℚ) (10015325364384,10015348477775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3773252381826,3790557634521), powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848)⟩ ![
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19280057817364,19339853615594), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19443127895856,19504204298278)⟩,⟨powerIntervalFromScaled (11299788388073559/31250000000000000:ℚ) (2237863704483,2242910653138), powerIntervalFromScaled (198612265990831903/500000000000000000:ℚ) (2569816593169,2575076181102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147547482737/102789888000:ℚ) (21517935072915,21595855200539), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21719286674596,21798893608813)⟩,⟨powerIntervalFromScaled (9146577405835217/15625000000000000:ℚ) (4547155528695,4552551072505), powerIntervalFromScaled (313346731517581903/500000000000000000:ℚ) (5027203534824,5032408639067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25320073856220,25431273281773), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25539459528054,25652666334535)⟩,⟨powerIntervalFromScaled (30174838509498559/31250000000000000:ℚ) (9497793682937,9498530107282), powerIntervalFromScaled (506035367803681903/500000000000000000:ℚ) (10177879008527,10178149450000)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3873167421732,3890453522848), powerIntervalFromScaled (83/128:ℚ) (3974468885433,3991723218545)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19443127895856,19504204298278), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19606923737570,19669292989217)⟩,⟨powerIntervalFromScaled (73296030790699779/200000000000000000:ℚ) (2282516293109,2287595935488), powerIntervalFromScaled (100616520485101023/250000000000000000:ℚ) (2619876599094,2625162432176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21719286674596,21798893608813), powerIntervalFromScaled (49615595537/34263296000:ℚ) (21921629293562,22002940281135)⟩,⟨powerIntervalFromScaled (118819206365499779/200000000000000000:ℚ) (4647134698635,4652496611228), powerIntervalFromScaled (158957702783051023/250000000000000000:ℚ) (5135445899247,5140598289206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25539459528054,25652666334535), powerIntervalFromScaled (32123402903/20557977600:ℚ) (25759845347792,25875077718844)⟩,⟨powerIntervalFromScaled (195222663434659779/200000000000000000:ℚ) (9650449000289,9650965700729), powerIntervalFromScaled (255761138725776023/250000000000000000:ℚ) (10340460405475,10340982136937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3974468885433,3991723218545), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19606923737570,19669292989217), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159)⟩,⟨powerIntervalFromScaled (185642253706834469/500000000000000000:ℚ) (2326689073588,2331799763941), powerIntervalFromScaled (407625125074506023/1000000000000000000:ℚ) (2669449861575,2674760265295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49615595537/34263296000:ℚ) (21921629293562,22002940281135), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22124963450131,22207995791005)⟩,⟨powerIntervalFromScaled (301377531506434469/500000000000000000:ℚ) (4747158461772,4752483490206), powerIntervalFromScaled (644912697359106023/1000000000000000000:ℚ) (5243760823857,5248857029166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (25759845347792,25875077718844), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25981231801978,26098507971381)⟩,⟨powerIntervalFromScaled (493288334217934469/500000000000000000:ℚ) (9803075991199,9803369380991), powerIntervalFromScaled (1033963915396706023/1000000000000000000:ℚ) (10503049714813,10503826607249)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (85/128:ℚ) (4181239807274,4198392010103)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159), powerIntervalFromScaled (56931969407/41115955200:ℚ) (19936694088320,20001685913549)⟩,⟨powerIntervalFromScaled (376006100134594793/1000000000000000000:ℚ) (2370364434425,2375504581413), powerIntervalFromScaled (412701452663110783/1000000000000000000:ℚ) (2718518061877,2723851420898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22124963450131,22207995791005), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22329289662626,22414060709748)⟩,⟨powerIntervalFromScaled (611357876425794793/1000000000000000000:ℚ) (4847206344601,4852491308516), powerIntervalFromScaled (653938932283010783/1000000000000000000:ℚ) (5352127321171,5357163947582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25981231801978,26098507971381), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26203619375424,26322957626944)⟩,⟨powerIntervalFromScaled (996984711610494793/1000000000000000000:ℚ) (9955655632520,9955722211987), powerIntervalFromScaled (1044828624002610783/1000000000000000000:ℚ) (10665627349416,10666663183291)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4181239807274,4198392010103), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (19936694088320,20001685913549), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539)⟩,⟨powerIntervalFromScaled (380644745658267861/1000000000000000000:ℚ) (2413525206631,2418693272627), powerIntervalFromScaled (208847429213709147/500000000000000000:ℚ) (2767063311535,2772418068983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22329289662626,22414060709748), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22534608447390,22621135606536)⟩,⟨powerIntervalFromScaled (619904303088867861/1000000000000000000:ℚ) (4947258242759,4952500034084), powerIntervalFromScaled (331454664413559147/500000000000000000:ℚ) (5460524764095,5465498493189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26203619375424,26322957626944), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26427008551231,26548427218458)⟩,⟨powerIntervalFromScaled (1007337274368667861/1000000000000000000:ℚ) (10108005506361,10108169150279), powerIntervalFromScaled (527819245009659147/500000000000000000:ℚ) (10828173969589,10829472435270)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (87/128:ℚ) (4393582368464,4410579757186)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20269371613023,20337035410999)⟩,⟨powerIntervalFromScaled (192600129841145983/500000000000000000:ℚ) (2456154651341,2461349151714), powerIntervalFromScaled (84521027694877559/200000000000000000:ℚ) (2815068140771,2820442797504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22534608447390,22621135606536), powerIntervalFromScaled (151445394359/102789888000:ℚ) (22740920318807,22829221048398)⟩,⟨powerIntervalFromScaled (314197088050445983/500000000000000000:ℚ) (5047294408895,5052489991534), powerIntervalFromScaled (134364740442857559/200000000000000000:ℚ) (5568932874424,5573840463305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26427008551231,26548427218458), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26651399810793,26774917276992)⟩,⟨powerIntervalFromScaled (508817093242495983/500000000000000000:ℚ) (10260200819759,10260598013926), powerIntervalFromScaled (213278665014737559/200000000000000000:ℚ) (10990670477463,10992235175631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4393582368464,4410579757186), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20269371613023,20337035410999), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522)⟩,⟨powerIntervalFromScaled (9741811500288221/25000000000000000:ℚ) (2498236448209,2503455950584), powerIntervalFromScaled (26714505702680199/62500000000000000:ℚ) (2862515487617,2867908601475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (22740920318807,22829221048398), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22948225789312,23038317600245)⟩,⟨powerIntervalFromScaled (15920683264748221/25000000000000000:ℚ) (5147295441225,5152441850730), powerIntervalFromScaled (42542616869698949/62500000000000000:ℚ) (5677331711983,5682169992959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26651399810793,26774917276992), powerIntervalFromScaled (819326371/513949440:ℚ) (26876793633816,27002428331771)⟩,⟨powerIntervalFromScaled (25696881994713221/25000000000000000:ℚ) (10412289945294,10412923930842), powerIntervalFromScaled (67318308941736449/62500000000000000:ℚ) (11153098011610,11154932453690)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20604959036235,20675344483438)⟩,⟨powerIntervalFromScaled (197030583255360111/500000000000000000:ℚ) (2539754684510,2544997808008), powerIntervalFromScaled (216087758725471949/500000000000000000:ℚ) (2909388687669,2914798872706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22948225789312,23038317600245), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23156525369411,23248425824884)⟩,⟨powerIntervalFromScaled (322601801832960111/500000000000000000:ℚ) (5247242272667,5252336615902), powerIntervalFromScaled (344741825797771949/500000000000000000:ℚ) (5785701664317,5790467544568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26876793633816,27002428331771), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27103190498328,27230960910192)⟩,⟨powerIntervalFromScaled (519030194058160111/500000000000000000:ℚ) (10564254908273,10565128841047), powerIntervalFromScaled (543868580063171949/500000000000000000:ℚ) (11315437941867,11317545550450)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4611513441070,4628301884962), powerIntervalFromScaled (179/256:ℚ) (4666871359303,4683598941917)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20604959036235,20675344483438), powerIntervalFromScaled (579358240637/411159552000:ℚ) (20689310881190,20760384534991)⟩,⟨powerIntervalFromScaled (404641134542461827/1000000000000000000:ℚ) (2640740366028,2646036710666), powerIntervalFromScaled (42831269426307717/100000000000000000:ℚ) (2871198901857,2876595264841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23156525369411,23248425824884), powerIntervalFromScaled (306139048403/205579776000:ℚ) (23261048109566,23353859489806)⟩,⟨powerIntervalFromScaled (659797767860061827/1000000000000000000:ℚ) (5422846068666,5427842030954), powerIntervalFromScaled (68766018974457717/100000000000000000:ℚ) (5763196801090,5767977969615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27103190498328,27230960910192), powerIntervalFromScaled (329679504211/205579776000:ℚ) (27216765220072,27345610435081)⟩,⟨powerIntervalFromScaled (1054464280751761827/1000000000000000000:ℚ) (10810479530068,10811749226626), powerIntervalFromScaled (108683528427207717/100000000000000000:ℚ) (11301653970968,11303738248207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4666871359303,4683598941917), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (579358240637/411159552000:ℚ) (20689310881190,20760384534991), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822)⟩,⟨powerIntervalFromScaled (101700346388700911/250000000000000000:ℚ) (2661514579919,2666821144419), powerIntervalFromScaled (430592562964959993/1000000000000000000:ℚ) (2893719258601,2899123864248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306139048403/205579776000:ℚ) (23261048109566,23353859489806), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23365819567692,23459546283033)⟩,⟨powerIntervalFromScaled (165993777098100911/250000000000000000:ℚ) (5473449776578,5478415788765), powerIntervalFromScaled (691986211986059993/1000000000000000000:ℚ) (5816633574482,5821378227002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (329679504211/205579776000:ℚ) (27216765220072,27345610435081), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27330590880695,27460515537833)⟩,⟨powerIntervalFromScaled (264886704860750911/250000000000000000:ℚ) (10887136068656,10888530714563), powerIntervalFromScaled (1092083137466059993/1000000000000000000:ℚ) (11381935613279,11384156134244)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (181/256:ℚ) (4778639166876,4795234522692)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822), powerIntervalFromScaled (34211119339/24185856000:ℚ) (20858560853043,20931020303245)⟩,⟨powerIntervalFromScaled (102235169680561463/250000000000000000:ℚ) (2682138598057,2687455067049), powerIntervalFromScaled (432851423230111979/1000000000000000000:ℚ) (2916087635533,2921500167050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23365819567692,23459546283033), powerIntervalFromScaled (102479450759/68526592000:ℚ) (23470839807065,23565486274330)⟩,⟨powerIntervalFromScaled (167034538719936463/250000000000000000:ℚ) (5524029955711,5528965328630), powerIntervalFromScaled (696298020338611979/1000000000000000000:ℚ) (5870051807209,5874759218566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27330590880695,27460515537833), powerIntervalFromScaled (66195761617/41115955200:ℚ) (27444667539484,27575676283862)⟩,⟨powerIntervalFromScaled (266153821545011463/250000000000000000:ℚ) (10963752483208,10965272827163), powerIntervalFromScaled (1097317021291811979/1000000000000000000:ℚ) (11462184152698,11464541715511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4778639166876,4795234522692), powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598)⟩ ![
    ⟨⟨powerIntervalFromScaled (34211119339/24185856000:ℚ) (20858560853043,20931020303245), powerIntervalFromScaled (291352211413/205579776000:ℚ) (20943459063929,21016616112499)⟩,⟨powerIntervalFromScaled (205529496100221569/500000000000000000:ℚ) (2702610568027,2707936632371), powerIntervalFromScaled (108772312760115089/250000000000000000:ℚ) (2938302100991,2943722248217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102479450759/68526592000:ℚ) (23470839807065,23565486274330), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23576108890845,23671679533337)⟩,⟨powerIntervalFromScaled (336143443801321569/500000000000000000:ℚ) (5574584336910,5579488390237), powerIntervalFromScaled (175148898281065089/250000000000000000:ℚ) (5923449167967,5928118622164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (27444667539484,27575676283862), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27558995255625,27691092738472)⟩,⟨powerIntervalFromScaled (534834830422271569/500000000000000000:ℚ) (11040326604232,11041973384384), powerIntervalFromScaled (275634228409440089/250000000000000000:ℚ) (11542397349832,11544892741731)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4835049562972,4851573509598), powerIntervalFromScaled (183/256:ℚ) (4891811289748,4908260267700)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (20943459063929,21016616112499), powerIntervalFromScaled (583819816889/411159552000:ℚ) (21028539480662,21102397266743)⟩,⟨powerIntervalFromScaled (4131563042646387/10000000000000000:ℚ) (2722928660516,2728264017251), powerIntervalFromScaled (109326505626877633/250000000000000000:ℚ) (2960360746215,2965788205571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23576108890845,23671679533337), powerIntervalFromScaled (308737656151/205579776000:ℚ) (23681626882073,23778126129564)⟩,⟨powerIntervalFromScaled (6764212869562387/10000000000000000:ℚ) (5625110669599,5629982731831), powerIntervalFromScaled (176219727197402633/250000000000000000:ℚ) (5976823343882,5981454134060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27558995255625,27691092738472), powerIntervalFromScaled (110759370653/68526592000:ℚ) (27673574088201,27806764966857)⟩,⟨powerIntervalFromScaled (10747099234342387/10000000000000000:ℚ) (11116856275598,11118630219580), powerIntervalFromScaled (276935698129727633/250000000000000000:ℚ) (11622572978650,11625206976016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4891811289748,4908260267700), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (583819816889/411159552000:ℚ) (21028539480662,21102397266743), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061)⟩,⟨powerIntervalFromScaled (207616296653924663/500000000000000000:ℚ) (2743091069049,2748435421346), powerIntervalFromScaled (109875428468126947/250000000000000000:ℚ) (2982261685108,2987696159546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (308737656151/205579776000:ℚ) (23681626882073,23778126129564), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23787393843675,23884826132392)⟩,⟨powerIntervalFromScaled (340270666724474663/500000000000000000:ℚ) (5675606721515,5680446129942), powerIntervalFromScaled (177286986476401947/250000000000000000:ℚ) (6030172040263,6034763468677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (27673574088201,27806764966857), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27788404096191,27922693034098)⟩,⟨powerIntervalFromScaled (539868027030874663/500000000000000000:ℚ) (11193339354404,11195241179360), powerIntervalFromScaled (278233659019051947/250000000000000000:ℚ) (11702708826356,11705482194742)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (185/256:ℚ) (5006389735572,5022678011387)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061), powerIntervalFromScaled (117210121003/82231910400:ℚ) (21199247098869,21274515794458)⟩,⟨powerIntervalFromScaled (417287837839799397/1000000000000000000:ℚ) (2763096009749,2768449066852), powerIntervalFromScaled (441676301503669129/1000000000000000000:ℚ) (3004003053989,3009444252937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23787393843675,23884826132392), powerIntervalFromScaled (12401478401/8223191040:ℚ) (23893409838459,23991779611077)⟩,⟨powerIntervalFromScaled (684647007701399397/1000000000000000000:ℚ) (5726070278451,5730876379138), powerIntervalFromScaled (713402683165569129/1000000000000000000:ℚ) (6083492980345,6088044358341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27788404096191,27922693034098), powerIntervalFromScaled (333577415833/205579776000:ℚ) (27903485338476,28038877005167)⟩,⟨powerIntervalFromScaled (1084748032952999397/1000000000000000000:ℚ) (11269773710835,11271804123447), powerIntervalFromScaled (1118112422574569129/1000000000000000000:ℚ) (11782802693248,11785716187404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (5006389735572,5022678011387), powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187)⟩ ![
    ⟨⟨powerIntervalFromScaled (117210121003/82231910400:ℚ) (21199247098869,21274515794458), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21284874383768,21360853259866)⟩,⟨powerIntervalFromScaled (419322016485993197/1000000000000000000:ℚ) (2782941721097,2788303198273), powerIntervalFromScaled (110957440473970283/250000000000000000:ℚ) (3025583011364,3031030650674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12401478401/8223191040:ℚ) (23893409838459,23991779611077), powerIntervalFromScaled (155343305981/102789888000:ℚ) (23999674929117,24098986634749)⟩,⟨powerIntervalFromScaled (688738290444993197/1000000000000000000:ℚ) (5776499144009,5781271291764), powerIntervalFromScaled (179410774846045283/250000000000000000:ℚ) (6136783905047,6141294553039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (27903485338476,28038877005167), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28018817873835,28155316944923)⟩,⟨powerIntervalFromScaled (1089745840446693197/1000000000000000000:ℚ) (11346157228040,11348316924560), powerIntervalFromScaled (280819032600395283/250000000000000000:ℚ) (11862852392584,11865906756491)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187), powerIntervalFromScaled (187/256:ℚ) (5122376493002,5138489570636)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21284874383768,21360853259866), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21370684041364,21447376254139)⟩,⟨powerIntervalFromScaled (105333776996437229/250000000000000000:ℚ) (2802626463689,2807996082174), powerIntervalFromScaled (445962071668959487/1000000000000000000:ℚ) (3046999737699,3052453539593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (23999674929117,24098986634749), powerIntervalFromScaled (103778754633/68526592000:ℚ) (24106189178227,24206447272412)⟩,⟨powerIntervalFromScaled (173203790630162229/250000000000000000:ℚ) (5826891139347,5831628697701), powerIntervalFromScaled (721869173496259487/1000000000000000000:ℚ) (6190042572738,6194511820182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28018817873835,28155316944923), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28134401760944,28272012918118)⟩,⟨powerIntervalFromScaled (273682364248112229/250000000000000000:ℚ) (11422487801995,11424777468272), powerIntervalFromScaled (1128425738066859487/1000000000000000000:ℚ) (11942855750471,11946051717361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5122376493002,5138489570636), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21370684041364,21447376254139), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056)⟩,⟨powerIntervalFromScaled (211663545595898249/500000000000000000:ℚ) (2822148520022,2827526006968), powerIntervalFromScaled (224036603783128731/500000000000000000:ℚ) (3068251435192,3073711128211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103778754633/68526592000:ℚ) (24106189178227,24206447272412), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24212952648251,24314161592942)⟩,⟨powerIntervalFromScaled (348438802439048249/500000000000000000:ℚ) (5877244102953,5881946444132), powerIntervalFromScaled (363040442277428731/500000000000000000:ℚ) (6243266758991,6247693944361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28134401760944,28272012918118), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28250237058383,28388964989394)⟩,⟨powerIntervalFromScaled (549849431574898249/500000000000000000:ℚ) (11498763341373,11501183652885), powerIntervalFromScaled (566780612100028731/500000000000000000:ℚ) (12022810605721,12026148898110)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (189/256:ℚ) (5239773532075,5255696745127)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056), powerIntervalFromScaled (590512181267/411159552000:ℚ) (21542850640729,21620979012320)⟩,⟨powerIntervalFromScaled (425297945068173337/1000000000000000000:ℚ) (2841506194261,2846891282680), powerIntervalFromScaled (450163146453438213/1000000000000000000:ℚ) (3089336327570,3094801646515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24212952648251,24314161592942), powerIntervalFromScaled (312635567773/205579776000:ℚ) (24319965401536,24422129665094)⟩,⟨powerIntervalFromScaled (700925598573873337/1000000000000000000:ℚ) (5927555890396,5932222395299), powerIntervalFromScaled (730278211730838213/1000000000000000000:ℚ) (6296454256368,6300838727132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28250237058383,28388964989394), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28366323824627,28506173223283)⟩,⟨powerIntervalFromScaled (1104654039587073337/1000000000000000000:ℚ) (11574981767425,11577533389306), powerIntervalFromScaled (1138682567549738213/1000000000000000000:ℚ) (12102714809734,12106196139450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5239773532075,5255696745127), powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869)⟩ ![
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (21542850640729,21620979012320), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21629207665366,21708058867559)⟩,⟨powerIntervalFromScaled (427247648690498739/1000000000000000000:ℚ) (2860697812041,2866090240754), powerIntervalFromScaled (18089274612693373/40000000000000000:ℚ) (3110252659869,3115723345751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312635567773/205579776000:ℚ) (24319965401536,24422129665094), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24427227500315,24530351557495)⟩,⟨powerIntervalFromScaled (704959124771198739/1000000000000000000:ℚ) (5977824374117,5982454432286), powerIntervalFromScaled (29378445372437373/40000000000000000:ℚ) (6349602874192,6353943986787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28366323824627,28506173223283), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28482662118056,28623637684210)⟩,⟨powerIntervalFromScaled (1109594967080298739/1000000000000000000:ℚ) (11651141013855,11653824600925), powerIntervalFromScaled (45751589879297373/40000000000000000:ℚ) (12182566226379,12186191294588)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869), powerIntervalFromScaled (191/256:ℚ) (5358582804580,5374301317681)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21629207665366,21708058867559), powerIntervalFromScaled (592742969393/411159552000:ℚ) (21715747228439,21795324434326)⟩,⟨powerIntervalFromScaled (429176181243031311/1000000000000000000:ℚ) (2879721720243,2885121233820), powerIntervalFromScaled (56784917658074323/125000000000000000:ℚ) (3130998698243,3136474498224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24427227500315,24530351557495), powerIntervalFromScaled (313934871647/205579776000:ℚ) (24534739006708,24638827338651)⟩,⟨powerIntervalFromScaled (708978164737931311/1000000000000000000:ℚ) (6028047443194,6032640452789), powerIntervalFromScaled (92328703962136823/125000000000000000:ℚ) (6402710438334,6407007558140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28482662118056,28623637684210), powerIntervalFromScaled (67495065491/41115955200:ℚ) (28599251996948,28741358436490)⟩,⟨powerIntervalFromScaled (1114521626512031311/1000000000000000000:ℚ) (11727239026700,11730055223493), powerIntervalFromScaled (143610342685124323/125000000000000000:ℚ) (12262362731869,12266132229105)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5358582804580,5374301317681), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (21715747228439,21795324434326), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101)⟩,⟨powerIntervalFromScaled (107770880504801279/250000000000000000:ℚ) (2898576286806,2903982635515), powerIntervalFromScaled (22815277576020899/50000000000000000:ℚ) (3151572729757,3157053397098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313934871647/205579776000:ℚ) (24534739006708,24638827338651), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24642499982721,24747557076943)⟩,⟨powerIntervalFromScaled (178245674961526279/250000000000000000:ℚ) (6078223003130,6082778370906), powerIntervalFromScaled (37139184170230899/50000000000000000:ℚ) (6455774790994,6460027292309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (28599251996948,28741358436490), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28716093519484,28859335544331)⟩,⟨powerIntervalFromScaled (279858499717526279/250000000000000000:ℚ) (11803273764207,11806223205005), powerIntervalFromScaled (57698076507170899/50000000000000000:ℚ) (12342102214647,12346016820840)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (193/256:ℚ) (5478806244418,5494305054594)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101), powerIntervalFromScaled (594973757519/411159552000:ℚ) (21889374134868,21970412884286)⟩,⟨powerIntervalFromScaled (216484825209644607/500000000000000000:ℚ) (2917259900520,2922672840269), powerIntervalFromScaled (229155236713744931/500000000000000000:ℚ) (3171973062203,3177458356206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24642499982721,24747557076943), powerIntervalFromScaled (105078058507/68526592000:ℚ) (24750510490249,24856540840628)⟩,⟨powerIntervalFromScaled (358486355785294607/500000000000000000:ℚ) (6128348975644,6132866116921), powerIntervalFromScaled (373461634530844931/500000000000000000:ℚ) (6508793790504,6513001056519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28716093519484,28859335544331), powerIntervalFromScaled (338774631329/205579776000:ℚ) (28833186743744,28977569071834)⟩,⟨powerIntervalFromScaled (562166032623444607/500000000000000000:ℚ) (11879243196726,11882326505583), powerIntervalFromScaled (579513046091144931/500000000000000000:ℚ) (12421782575276,12425842959781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5478806244418,5494305054594), powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213)⟩ ![
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (21889374134868,21970412884286), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21976461560546,22058235858212)⟩,⟨powerIntervalFromScaled (434834545950047203/1000000000000000000:ℚ) (2935770970843,2941190263127), powerIntervalFromScaled (230147042222213279/500000000000000000:ℚ) (3192198023908,3197687709862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105078058507/68526592000:ℚ) (24750510490249,24856540840628), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24858770591071,24965778697842)⟩,⟨powerIntervalFromScaled (720948181488147203/1000000000000000000:ℚ) (6178423298464,6182901637101), powerIntervalFromScaled (375524184203713279/500000000000000000:ℚ) (6561765311117,6565926733889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (28833186743744,28977569071834), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28950531727713,29096059082992)⟩,⟨powerIntervalFromScaled (1129215806837647203/1000000000000000000:ℚ) (11955145306585,11958363097360), powerIntervalFromScaled (582038203461213279/500000000000000000:ℚ) (12501401726313,12505608547936)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213), powerIntervalFromScaled (195/256:ℚ) (5600445767952,5615709705957)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21976461560546,22058235858212), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22063731689300,22146244725135)⟩,⟨powerIntervalFromScaled (436678188223535067/1000000000000000000:ℚ) (2954107927717,2959533339558), powerIntervalFromScaled (231128181072631303/500000000000000000:ℚ) (3212245963561,3217739812684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24858770591071,24965778697842), powerIntervalFromScaled (3723923287/2418585600:ℚ) (24967280346857,25075270716600)⟩,⟨powerIntervalFromScaled (724909091276035067/1000000000000000000:ℚ) (6228443925121,6232882893490), powerIntervalFromScaled (377579480645881303/500000000000000000:ℚ) (6614687242820,6618802223247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28950531727713,29096059082992), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29068128529276,29214805641692)⟩,⟨powerIntervalFromScaled (1134085204940235067/1000000000000000000:ℚ) (12030978087989,12034330964374), powerIntervalFromScaled (584556226900481303/500000000000000000:ℚ) (12580957592213,12585311499244)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5600445767952,5615709705957), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22063731689300,22146244725135), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239)⟩,⟨powerIntervalFromScaled (438500556955535179/1000000000000000000:ℚ) (2972269221379,2977700525273), powerIntervalFromScaled (29012330263607557/62500000000000000:ℚ) (3232115250033,3237613039415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3723923287/2418585600:ℚ) (24967280346857,25075270716600), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25076039819166,25185016964792)⟩,⟨powerIntervalFromScaled (728855422711235179/1000000000000000000:ℚ) (6278408824756,6282807863716), powerIntervalFromScaled (47453439229563807/62500000000000000:ℚ) (6667557491129,6671625438924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29068128529276,29214805641692), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29185977206222,29333808811715)⟩,⟨powerIntervalFromScaled (1138940240953135179/1000000000000000000:ℚ) (12106739546895,12110228102446), powerIntervalFromScaled (73383388272832557/62500000000000000:ℚ) (12660448109212,12664949739449)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (197/256:ℚ) (5723503274346,5738517005976)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239), powerIntervalFromScaled (599435333771/411159552000:ℚ) (22238820219931,22322820318631)⟩,⟨powerIntervalFromScaled (55037703995636557/125000000000000000:ℚ) (2990253322198,2995690296052), powerIntervalFromScaled (466116828461923367/1000000000000000000:ℚ) (3251804272199,3257305784748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25076039819166,25185016964792), powerIntervalFromScaled (317832783269/205579776000:ℚ) (25185049069443,25295017510191)⟩,⟨powerIntervalFromScaled (91598394708711557/125000000000000000:ℚ) (6328315981931,6332674540798), powerIntervalFromScaled (763336547617923367/1000000000000000000:ℚ) (6720373976912,6724394310575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29185977206222,29333808811715), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29304077816241,29453068656734)⟩,⟨powerIntervalFromScaled (142972612046911557/125000000000000000:ℚ) (12182427700922,12186052519089), powerIntervalFromScaled (1179141662272223367/1000000000000000000:ℚ) (12739871225214,12744521205995)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5723503274346,5738517005976), powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901)⟩ ![
    ⟨⟨powerIntervalFromScaled (599435333771/411159552000:ℚ) (22238820219931,22322820318631), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22326638703589,22411387135348)⟩,⟨powerIntervalFromScaled (442081393173461131/1000000000000000000:ℚ) (3008058720498,3013501147582), powerIntervalFromScaled (234007486395037963/500000000000000000:ℚ) (3271311438789,3276816463170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317832783269/205579776000:ℚ) (25185049069443,25295017510191), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25294308159024,25405272420445)⟩,⟨powerIntervalFromScaled (736704278124661131/1000000000000000000:ℚ) (6378163396432,6382480932955), powerIntervalFromScaled (383701750649887963/500000000000000000:ℚ) (6773134636196,6777106782990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29304077816241,29453068656734), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29422430416929,29572585240320)⟩,⟨powerIntervalFromScaled (1148607152804461131/1000000000000000000:ℚ) (12258040579229,12261802233384), powerIntervalFromScaled (592067391643637963/500000000000000000:ℚ) (12819224899705,12824023847936)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901), powerIntervalFromScaled (199/256:ℚ) (5847980645889,5862728673272)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22326638703589,22411387135348), powerIntervalFromScaled (601666121897/411159552000:ℚ) (22414640053883,22500140025353)⟩,⟨powerIntervalFromScaled (55479977575336229/125000000000000000:ℚ) (3025683926395,3031131595276), powerIntervalFromScaled (469891695224602611/1000000000000000000:ℚ) (3290635178211,3296143508790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25294308159024,25405272420445), powerIntervalFromScaled (106377362381/68526592000:ℚ) (25403817149136,25515781763085)⟩,⟨powerIntervalFromScaled (92575845768273729/125000000000000000:ℚ) (6427949083093,6432225063424), powerIntervalFromScaled (771455868997802611/1000000000000000000:ℚ) (6825837419995,6829760815915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29422430416929,29572585240320), powerIntervalFromScaled (342672542951/205579776000:ℚ) (29541035065783,29692358625936)⟩,⟨powerIntervalFromScaled (144177373992086229/125000000000000000:ℚ) (12333576222422,12337475275891), powerIntervalFromScaled (1189113555282902611/1000000000000000000:ℚ) (12898507103630,12903455625812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5847980645889,5862728673272), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (601666121897/411159552000:ℚ) (22414640053883,22500140025353), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536)⟩,⟨powerIntervalFromScaled (445576894374806661/1000000000000000000:ℚ) (3043127469637,3048580174127), powerIntervalFromScaled (471746973897343359/1000000000000000000:ℚ) (3309773938400,3315285375189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106377362381/68526592000:ℚ) (25403817149136,25515781763085), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25513576100894,25626545605522)⟩,⟨powerIntervalFromScaled (744494603900106661/1000000000000000000:ℚ) (6477671071617,6481904970284), powerIntervalFromScaled (775493631095943359/1000000000000000000:ℚ) (6878480294129,6882354383881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (29541035065783,29692358625936), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29659891820205,29812388876941)⟩,⟨powerIntervalFromScaled (1158216395564806661/1000000000000000000:ℚ) (12409032682440,12413069688533), powerIntervalFromScaled (1194077958237843359/1000000000000000000:ℚ) (12977715819301,12982814511562)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (201/256:ℚ) (5973879748320,5988346411182)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536), powerIntervalFromScaled (603896910023/411159552000:ℚ) (22591191517206,22678204204717)⟩,⟨powerIntervalFromScaled (223646297355508521/500000000000000000:ℚ) (3060387899449,3065845438544), powerIntervalFromScaled (473580787048613563/1000000000000000000:ℚ) (3328726186671,3334240535262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25513576100894,25626545605522), powerIntervalFromScaled (320431391017/205579776000:ℚ) (25623585075305,25737564015046)⟩,⟨powerIntervalFromScaled (374183886823408521/500000000000000000:ℚ) (6527327406394,6531518706273), powerIntervalFromScaled (779516768081513563/1000000000000000000:ℚ) (6931061239052,6934885476019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29659891820205,29812388876941), powerIntervalFromScaled (4586291291/2741063680:ℚ) (29779000737503,29932676056589)⟩,⟨powerIntervalFromScaled (581499672788958521/500000000000000000:ℚ) (12484408022467,12488583524504), powerIntervalFromScaled (1199027972235813563/1000000000000000000:ℚ) (13056849040293,13062098488417)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5973879748320,5988346411182), powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800)⟩ ![
    ⟨⟨powerIntervalFromScaled (603896910023/411159552000:ℚ) (22591191517206,22678204204717), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22679741711482,22767515583641)⟩,⟨powerIntervalFromScaled (280616813706743/625000000000000:ℚ) (3077463784384,3082925962206), powerIntervalFromScaled (1485603478205631/3125000000000000:ℚ) (3347490409558,3353007481074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (25623585075305,25737564015046), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25733844133265,25848837058830)⟩,⟨powerIntervalFromScaled (940282822175861/1250000000000000:ℚ) (6576916146335,6581064338623), powerIntervalFromScaled (4897032878404387/6250000000000000:ℚ) (6983578249685,6987352095906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (29779000737503,29932676056589), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29898361874886,30053220228033)⟩,⟨powerIntervalFromScaled (1459709779950611/1250000000000000:ℚ) (12559700316826,12564014848173), powerIntervalFromScaled (3762386179578131/3125000000000000:ℚ) (13135904771358,13141305550808)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22679741711482,22767515583641), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22857391227886,22946697143345)⟩,⟨powerIntervalFromScaled (8868758728829183/20000000000000000:ℚ) (3021652821052,3027099304732), powerIntervalFromScaled (486152323118942741/1000000000000000000:ℚ) (3459580823651,3465110893936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25733844133265,25848837058830), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25955112742886,26072147317274)⟩,⟨powerIntervalFromScaled (14976963572395183/20000000000000000:ℚ) (6533494950826,6537680920001), powerIntervalFromScaled (798697340511842741/1000000000000000000:ℚ) (7183500467019,7187077091034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29898361874886,30053220228033), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30137841038281,30295079798387)⟩,⟨powerIntervalFromScaled (23305999055637183/20000000000000000:ℚ) (12520715597562,12524958057208), powerIntervalFromScaled (1220990588623142741/1000000000000000000:ℚ) (13409800725700,13415731335549)⟩⟩])

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22857391227886,22946697143345), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23035773184158,23126624069184)⟩,⟨powerIntervalFromScaled (446639869110792409/1000000000000000000:ℚ) (3053817608343,3059273324432), powerIntervalFromScaled (24485330928393409/50000000000000000:ℚ) (3496868955696,3502402129790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25955112742886,26072147317274), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26177382414774,26296476915871)⟩,⟨powerIntervalFromScaled (756412020610792409/1000000000000000000:ℚ) (6630846864052,6634947536289), powerIntervalFromScaled (40334595161828409/50000000000000000:ℚ) (7289569737471,7293038313622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30137841038281,30295079798387), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30378329766184,30537968091142)⟩,⟨powerIntervalFromScaled (1174684850150292409/1000000000000000000:ℚ) (12669174002191,12673691894397), powerIntervalFromScaled (61542051038183409/50000000000000000:ℚ) (13569076800880,13575319413556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23035773184158,23126624069184), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559)⟩,⟨powerIntervalFromScaled (112438956353331493/250000000000000000:ℚ) (3085223333093,3090687571650), powerIntervalFromScaled (493174640946315963/1000000000000000000:ℚ) (3533375260902,3538910894003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26177382414774,26296476915871), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26400653632227,26521826387767)⟩,⟨powerIntervalFromScaled (190979187118731493/250000000000000000:ℚ) (6727892842492,6731906347031), powerIntervalFromScaled (814627608067115963/1000000000000000000:ℚ) (7395349637623,7398708150010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30378329766184,30537968091142), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30619828512885,30781885607794)⟩,⟨powerIntervalFromScaled (296002870903981493/250000000000000000:ℚ) (12817263452307,12822058709433), powerIntervalFromScaled (1240633530069815963/1000000000000000000:ℚ) (13728010598094,13734567357197)⟩⟩])

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23394735704735,23488715439737)⟩,⟨powerIntervalFromScaled (452785652871491067/1000000000000000000:ℚ) (3115859547063,3121331635578), powerIntervalFromScaled (496556221548459363/1000000000000000000:ℚ) (3569088432109,3574625921511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26400653632227,26521826387767), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26624926876842,26748196264248)⟩,⟨powerIntervalFromScaled (771362225827691067/1000000000000000000:ℚ) (6824618073149,6828542603915), powerIntervalFromScaled (822504303999559363/1000000000000000000:ℚ) (7500824745993,7504071247116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30619828512885,30781885607794), powerIntervalFromScaled (58303119043/34263296000:ℚ) (30862337731182,31026832848210)⟩,⟨powerIntervalFromScaled (1193279713893491067/1000000000000000000:ℚ) (12964969112472,12970043589131), powerIntervalFromScaled (1250367962395759363/1000000000000000000:ℚ) (13886586622862,13893459590408)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23394735704735,23488715439737), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23575316910667,23670880591868)⟩,⟨powerIntervalFromScaled (22786460023012833/50000000000000000:ℚ) (3145716097058,3151195399489), powerIntervalFromScaled (249925596636839839/500000000000000000:ℚ) (3603997452318,3609536236446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26624926876842,26748196264248), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26850202628523,26975587074756)⟩,⟨powerIntervalFromScaled (38937415883547833/50000000000000000:ℚ) (6921007957367,6924841772508), powerIntervalFromScaled (415160920781239839/500000000000000000:ℚ) (7605979853470,7609112463778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (30862337731182,31026832848210), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31105857872389,31272810310637)⟩,⟨powerIntervalFromScaled (60124470155247833/50000000000000000:ℚ) (13112276314597,13117631788138), powerIntervalFromScaled (630022082575289839/500000000000000000:ℚ) (14044789548312,14051980705202)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23575316910667,23670880591868), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23756631839739,23853792524983)⟩,⟨powerIntervalFromScaled (458586318580162743/1000000000000000000:ℚ) (3174783121187,3180269036991), powerIntervalFromScaled (503059390595693063/1000000000000000000:ℚ) (3638091591027,3643631148466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26850202628523,26975587074756), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27076481365495,27203999346902)⟩,⟨powerIntervalFromScaled (786074890365762743/1000000000000000000:ℚ) (7017048106274,7020789527694), powerIntervalFromScaled (838080072787593063/1000000000000000000:ℚ) (7710799958917,7713816866348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31105857872389,31272810310637), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31350389386346,31519818491716)⟩,⟨powerIntervalFromScaled (1211640414752362743/1000000000000000000:ℚ) (13259170555207,13264808726203), powerIntervalFromScaled (1269661987268993063/1000000000000000000:ℚ) (14202604212496,14210115458989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23756631839739,23853792524983), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007)⟩,⟨powerIntervalFromScaled (115339214757933097/250000000000000000:ℚ) (3203051045349,3208543008498), powerIntervalFromScaled (506180649534192283/1000000000000000000:ℚ) (3671360400789,3676900249301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27076481365495,27203999346902), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27303763564317,27433433606478)⟩,⟨powerIntervalFromScaled (198335452901833097/250000000000000000:ℚ) (7112724336435,7116371749323), powerIntervalFromScaled (845778851181292283/1000000000000000000:ℚ) (7815270264953,7818169724470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31350389386346,31519818491716), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31595932721432,31767857886491)⟩,⟨powerIntervalFromScaled (305183153423108097/250000000000000000:ℚ) (13405637492816,13411559985551), powerIntervalFromScaled (1279221279182592283/1000000000000000000:ℚ) (14360015615793,14367848771982)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24121464139338,24221858136767)⟩,⟨powerIntervalFromScaled (116010168747229989/250000000000000000:ℚ) (3230510579909,3236008057909), powerIntervalFromScaled (101842961525220247/200000000000000000:ℚ) (3703793713954,3709333409493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27303763564317,27433433606478), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27532049699895,27663890377474)⟩,⟨powerIntervalFromScaled (200137237599854989/250000000000000000:ℚ) (7208022665657,7211574518014), powerIntervalFromScaled (170683606339360247/200000000000000000:ℚ) (7919376173894,7922156507027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31595932721432,31767857886491), powerIntervalFromScaled (177507964877/102789888000:ℚ) (31842488324574,32016928988421)⟩,⟨powerIntervalFromScaled (307441466527729989/250000000000000000:ℚ) (13551662945366,13557871308324), powerIntervalFromScaled (257744378558300247/200000000000000000:ℚ) (14517008918390,14525165724677)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24121464139338,24221858136767), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24304982143369,24407012513996)⟩,⟨powerIntervalFromScaled (58329702621817259/125000000000000000:ℚ) (3257152716589,3262655209486), powerIntervalFromScaled (102432340779624201/200000000000000000:ℚ) (3735381639601,3740920775320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27532049699895,27663890377474), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27761340245490,27895370182088)⟩,⟨powerIntervalFromScaled (100962022128779759/125000000000000000:ℚ) (7302929308984,7306384111145), powerIntervalFromScaled (172199494141464201/200000000000000000:ℚ) (8023103283874,8025762878243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (31842488324574,32016928988421), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32090056641255,32267032289391)⟩,⟨powerIntervalFromScaled (154842504937267259/125000000000000000:ℚ) (13697232887761,13703728594119), powerIntervalFromScaled (259632736287524201/200000000000000000:ℚ) (14673569437849,14682051555422)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24304982143369,24407012513996), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24489235137559,24592915069342)⟩,⟨powerIntervalFromScaled (469147552836799521/1000000000000000000:ℚ) (3282968725554,3288475764934), powerIntervalFromScaled (20600847153591037/40000000000000000:ℚ) (3766114560646,3771652765892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27761340245490,27895370182088), powerIntervalFromScaled (167037040847/102789888000:ℚ) (27991635672739,28127873540740)⟩,⟨powerIntervalFromScaled (814783363048899521/1000000000000000000:ℚ) (7397430674851,7400786999003), powerIntervalFromScaled (34740681039183037/40000000000000000:ℚ) (8126437385098,8128974693950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32090056641255,32267032289391), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32338638115528,32518168279720)⟩,⟨powerIntervalFromScaled (1247655002625399521/1000000000000000000:ℚ) (13842333449487,13849117897602), powerIntervalFromScaled (52301859995103037/40000000000000000:ℚ) (14829682646745,14838491658055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24489235137559,24592915069342), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377)⟩,⟨powerIntervalFromScaled (471570327724144223/1000000000000000000:ℚ) (3307950152655,3313461300639), powerIntervalFromScaled (12944826859439683/25000000000000000:ℚ) (3795983131120,3801520070437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (27991635672739,28127873540740), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28222936451655,28361400972085)⟩,⟨powerIntervalFromScaled (821810381242144223/1000000000000000000:ℚ) (7491513361377,7494769841080), powerIntervalFromScaled (21899413916209683/25000000000000000:ℚ) (8229364456259,8231777997989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32338638115528,32518168279720), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32588233190019,32770337448177)⟩,⟨powerIntervalFromScaled (1256510625521044223/1000000000000000000:ℚ) (13986950912280,13994025426182), powerIntervalFromScaled (32921755106439683/25000000000000000:ℚ) (14985334170386,14994471579629)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25046407198856,25155115264452)⟩,⟨powerIntervalFromScaled (7149710154788939/15625000000000000:ℚ) (3164550275585,3170033909069), powerIntervalFromScaled (269646075167092781/500000000000000000:ℚ) (4030194745288,4035709713114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28222936451655,28361400972085), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28688555936536,28831530118730)⟩,⟨powerIntervalFromScaled (25389148482949753/31250000000000000:ℚ) (7366311064199,7369700019027), powerIntervalFromScaled (453466817880992781/500000000000000000:ℚ) (8660918595909,8662792415599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32588233190019,32770337448177), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33090465903122,33277777266841)⟩,⟨powerIntervalFromScaled (39030700790337253/31250000000000000:ℚ) (13863980423136,13870808144949), powerIntervalFromScaled (675779175286542781/500000000000000000:ℚ) (15568959502042,15579349799158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25046407198856,25155115264452), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25421535926024,25533662610502)⟩,⟨powerIntervalFromScaled (92333487201099813/200000000000000000:ℚ) (3206224876395,3211717495014), powerIntervalFromScaled (108909317434472539/200000000000000000:ℚ) (4088116534993,4093622863086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28688555936536,28831530118730), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29158202428354,29305761736455)⟩,⟨powerIntervalFromScaled (165176461954699813/200000000000000000:ℚ) (7546205334327,7549402954884), powerIntervalFromScaled (184351299953532539/200000000000000000:ℚ) (8870043325374,8871643876352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33090465903122,33277777266841), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33596758293507,33789355624859)⟩,⟨powerIntervalFromScaled (253214661286419813/200000000000000000:ℚ) (14143653230318,14151044597310), powerIntervalFromScaled (274023177721612539/200000000000000000:ℚ) (15884099873533,15895180512285)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25421535926024,25533662610502), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25799612096892,25915210922017)⟩,⟨powerIntervalFromScaled (465401889140692689/1000000000000000000:ℚ) (3244466565398,3249966711428), powerIntervalFromScaled (549448370523182257/1000000000000000000:ℚ) (4142389138470,4147886250325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29158202428354,29305761736455), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29631879630184,29784099912257)⟩,⟨powerIntervalFromScaled (839068539373692689/1000000000000000000:ℚ) (7724187949988,7727189924580), powerIntervalFromScaled (936337269547182257/1000000000000000000:ℚ) (9077306185148,9078628588570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33596758293507,33789355624859), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34107113851966,34305076377522)⟩,⟨powerIntervalFromScaled (1282924125888992689/1000000000000000000:ℚ) (14421138600099,14429097458025), powerIntervalFromScaled (1388434916073682257/1000000000000000000:ℚ) (16197161760396,16208937538749)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25799612096892,25915210922017), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914)⟩,⟨powerIntervalFromScaled (234391865297763277/500000000000000000:ℚ) (3279222569907,3284728968556), powerIntervalFromScaled (553996294624213283/1000000000000000000:ℚ) (4192948515268,4198436078624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29631879630184,29784099912257), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30109591220321,30266548706096)⟩,⟨powerIntervalFromScaled (426005241962363277/500000000000000000:ℚ) (7900161101827,7902963577997), powerIntervalFromScaled (950674873542413283/1000000000000000000:ℚ) (9282602614089,9283642497190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34107113851966,34305076377522), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34621536047434,34824943356256)⟩,⟨powerIntervalFromScaled (649766953051463277/500000000000000000:ℚ) (14696334581997,14704864213132), powerIntervalFromScaled (1406514338558413283/1000000000000000000:ℚ) (16508036275530,16520511381185)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26564616610792,26687321296749)⟩,⟨powerIntervalFromScaled (471811899777073587/1000000000000000000:ℚ) (3310444347471,3315955890041), powerIntervalFromScaled (558189174078043939/1000000000000000000:ℚ) (4239734661961,4245212572078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30109591220321,30266548706096), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30591340852629,30753112151268)⟩,⟨powerIntervalFromScaled (864707204261473587/1000000000000000000:ℚ) (8074029654504,8076629231031), powerIntervalFromScaled (964768259529943939/1000000000000000000:ℚ) (9485830687836,9486584176060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34621536047434,34824943356256), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35140028327282,35348960368938)⟩,⟨powerIntervalFromScaled (1315901686972773587/1000000000000000000:ℚ) (14969141421703,14978244552805), powerIntervalFromScaled (1424353081296943939/1000000000000000000:ℚ) (16816616732357,16829794750532)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26564616610792,26687321296749), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26951549837042,27077888746928)⟩,⟨powerIntervalFromScaled (231682301574399/488281250000000:ℚ) (3338087543517,3343603270402), powerIntervalFromScaled (562025843181543707/1000000000000000000:ℚ) (4282691564463,4288159927227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30591340852629,30753112151268), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31077132156887,31243794254786)⟩,⟨powerIntervalFromScaled (27411180556502161/31250000000000000:ℚ) (8245701062054,8248094780897), powerIntervalFromScaled (978616393967343707/1000000000000000000:ℚ) (9686891037754,9687354746828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35140028327282,35348960368938), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35662594117601,35877131200207)⟩,⟨powerIntervalFromScaled (20812914457396393/15625000000000000:ℚ) (15239461504797,15249140315089), powerIntervalFromScaled (1441950088509443707/1000000000000000000:ℚ) (17122798589338,17136682510567)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26951549837042,27077888746928), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (219887491851987231/500000000000000000:ℚ) (2984991035371,2990426367045), powerIntervalFromScaled (302582256819175983/500000000000000000:ℚ) (4775112116118,4780426266854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31077132156887,31243794254786), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (426166607844237231/500000000000000000:ℚ) (7904565537258,7907362944050), powerIntervalFromScaled (521055697580475983/500000000000000000:ℚ) (10624892420554,10625863021440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35662594117601,35877131200207), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (655439705879937231/500000000000000000:ℚ) (14885263210441,14894189205307), powerIntervalFromScaled (756476647930725983/500000000000000000:ℚ) (18375985917326,18392843734283)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T6Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T6Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T6Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T6Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T6Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T6Pack4Fast.wy smallRowParametersB2T6Pack4Fast.wz smallRowParametersB2T6Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T7Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6730235273129/8000000000000:ℚ),(5254099273129/8000000000000:ℚ),(-20803/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (228501419646642783/250000000000000000:ℚ) (8760493281816,8762237919970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (217515088243217783/250000000000000000:ℚ) (8147698227014,8150210130005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (220042459864017783/250000000000000000:ℚ) (8287405649389,8289748543387)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (448124908558,454705852568), powerIntervalFromScaled (7463809213/25697472000:ℚ) (718355419936,727291767332)⟩,⟨powerIntervalFromScaled (198884805083326071/250000000000000000:ℚ) (7141737072499,7145355594874), powerIntervalFromScaled (889024301560918553/1000000000000000000:ℚ) (8410392991544,8412584171793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519)⟩,⟨powerIntervalFromScaled (169965762578651071/250000000000000000:ℚ) (5667283615621,5672128452935), powerIntervalFromScaled (788385032956918553/1000000000000000000:ℚ) (7047418387195,7051130178895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1050842083344,1062016288281), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1458077259571,1471317666381)⟩,⟨powerIntervalFromScaled (180284157607101071/250000000000000000:ℚ) (6180800208876,6185276690434), powerIntervalFromScaled (828752584082318553/1000000000000000000:ℚ) (7584833866565,7587989556066)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (718355419936,727291767332), powerIntervalFromScaled (16410832111/51394944000:ℚ) (878957218830,889048872005)⟩,⟨powerIntervalFromScaled (84332272005509091/100000000000000000:ℚ) (7781892307393,7784829520711), powerIntervalFromScaled (890308105690363913/1000000000000000000:ℚ) (8428273011846,8430441909816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2097435363260,2112871799723)⟩,⟨powerIntervalFromScaled (72094042728329091/100000000000000000:ℚ) (6178325500794,6182803915810), powerIntervalFromScaled (775215866108063913/1000000000000000000:ℚ) (6874854744904,6878732249877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1458077259571,1471317666381), powerIntervalFromScaled (437175413/1007744000:ℚ) (1688343195444,1702502180245)⟩,⟨powerIntervalFromScaled (76197738923109091/100000000000000000:ℚ) (6702771097497,6706807369756), powerIntervalFromScaled (816335921726863913/1000000000000000000:ℚ) (7418184615631,7421519068667)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (878957218830,889048872005), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830)⟩,⟨powerIntervalFromScaled (170768173393831407/200000000000000000:ℚ) (7925151411291,7927925075460), powerIntervalFromScaled (180039439917339081/200000000000000000:ℚ) (8566409217110,8568404055834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2097435363260,2112871799723), powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662)⟩,⟨powerIntervalFromScaled (145017403297191407/200000000000000000:ℚ) (6230693898456,6235131081682), powerIntervalFromScaled (155669877028739081/200000000000000000:ℚ) (6915790752035,6919629529171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1688343195444,1702502180245), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1936591888796,1951575455489)⟩,⟨powerIntervalFromScaled (153097629260651407/200000000000000000:ℚ) (6748270229110,6752265162105), powerIntervalFromScaled (163851720385059081/200000000000000000:ℚ) (7457304277435,7460597267904)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1056838810933,1068048248830), powerIntervalFromScaled (37271305277/102789888000:ℚ) (1152321238335,1164070609555)⟩,⟨powerIntervalFromScaled (870309914722583611/1000000000000000000:ℚ) (8151137856699,8153645641627), powerIntervalFromScaled (178901429836681793/200000000000000000:ℚ) (8486839582618,8488935095749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2465920891790,2482182435299)⟩,⟨powerIntervalFromScaled (738498732148183611/1000000000000000000:ℚ) (6401040594471,6405339107641), powerIntervalFromScaled (153246669983681793/200000000000000000:ℚ) (6757940694315,6761926781456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1936591888796,1951575455489), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2067507370071,2082864077503)⟩,⟨powerIntervalFromScaled (778430567927783611/1000000000000000000:ℚ) (6916852351314,6920690119261), powerIntervalFromScaled (161306368279421793/200000000000000000:ℚ) (7287441204366,7290911971680)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (37271305277/102789888000:ℚ) (1152321238335,1164070609555), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1252195878525,1264470059475)⟩,⟨powerIntervalFromScaled (872432514590831331/1000000000000000000:ℚ) (8180411771588,8182884420415), powerIntervalFromScaled (896476917328107863/1000000000000000000:ℚ) (8514357871648,8516418693926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2465920891790,2482182435299), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812)⟩,⟨powerIntervalFromScaled (737651104257131331/1000000000000000000:ℚ) (6390231054904,6394538572008), powerIntervalFromScaled (765116951982607863/1000000000000000000:ℚ) (6743454917733,6747454247665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2067507370071,2082864077503), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2202974625842,2218676367131)⟩,⟨powerIntervalFromScaled (777011883825231331/1000000000000000000:ℚ) (6898308228947,6902163590255), powerIntervalFromScaled (804958304154507863/1000000000000000000:ℚ) (7266526614397,7270018861949)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1252195878525,1264470059475), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1356485075081,1369267148452)⟩,⟨powerIntervalFromScaled (873537198355033143/1000000000000000000:ℚ) (8195660361100,8198114645362), powerIntervalFromScaled (56089419361837863/62500000000000000:ℚ) (8527692912474,8529736875865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2729212398919,2745902090194)⟩,⟨powerIntervalFromScaled (735873704180833143/1000000000000000000:ℚ) (6367583437857,6371909730367), powerIntervalFromScaled (47691920286556613/62500000000000000:ℚ) (6716930056915,6720953514349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2202974625842,2218676367131), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2343011323611,2359028529739)⟩,⟨powerIntervalFromScaled (774561060226333143/1000000000000000000:ℚ) (6866310264878,6870195807272), powerIntervalFromScaled (50147052191106613/62500000000000000:ℚ) (7231938547457,7235466119841)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1356485075081,1369267148452), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223)⟩,⟨powerIntervalFromScaled (174725011161412937/200000000000000000:ℚ) (8196873499046,8199326320440), powerIntervalFromScaled (701070133401757/781250000000000:ℚ) (8526840719445,8528885761163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2729212398919,2745902090194), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838)⟩,⟨powerIntervalFromScaled (146633722849112937/200000000000000000:ℚ) (6333164705853,6337519300267), powerIntervalFromScaled (2375303244907653/3125000000000000:ℚ) (6678442505079,6682500691314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2343011323611,2359028529739), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2487634685154,2503936357218)⟩,⟨powerIntervalFromScaled (154215918921512937/200000000000000000:ℚ) (6820938297705,6824866251251), powerIntervalFromScaled (2495991080941403/3125000000000000:ℚ) (7183762622260,7187338982117)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (39/128:ℚ) (795445405359,804955424234)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1465210439281,1478481745223), powerIntervalFromScaled (28308368783/68526592000:ℚ) (1521243249878,1534751643307)⟩,⟨powerIntervalFromScaled (878435509968491117/1000000000000000000:ℚ) (8263384128004,8265756335339), powerIntervalFromScaled (891467373154970929/1000000000000000000:ℚ) (8444429016446,8446577731596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838), powerIntervalFromScaled (57819022393/102789888000:ℚ) (2936002010473,2952943551862)⟩,⟨powerIntervalFromScaled (736616319112991117/1000000000000000000:ℚ) (6377042696635,6381361161901), powerIntervalFromScaled (751370242220270929/1000000000000000000:ℚ) (6565904364766,6570062178321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2487634685154,2503936357218), powerIntervalFromScaled (108465562157/205579776000:ℚ) (2561671630590,2578103472618)⟩,⟨powerIntervalFromScaled (774100327037391117/1000000000000000000:ℚ) (6860300256784,6864191442956), powerIntervalFromScaled (789224948567670929/1000000000000000000:ℚ) (7058470750679,7062171710647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (795445405359,804955424234), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (28308368783/68526592000:ℚ) (1521243249878,1534751643307), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1578392899837,1592133083895)⟩,⟨powerIntervalFromScaled (438851336687528027/500000000000000000:ℚ) (8253240613211,8255625167128), powerIntervalFromScaled (445346141953077073/500000000000000000:ℚ) (8433625970996,8435788186956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57819022393/102789888000:ℚ) (2936002010473,2952943551862), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3006714414072,3023726116650)⟩,⟨powerIntervalFromScaled (367271685049778027/500000000000000000:ℚ) (6350649204506,6354989456782), powerIntervalFromScaled (374608203923327073/500000000000000000:ℚ) (6538223622172,6542405498354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108465562157/205579776000:ℚ) (2561671630590,2578103472618), powerIntervalFromScaled (54974387921/102789888000:ℚ) (2636861510021,2653415249892)⟩,⟨powerIntervalFromScaled (385787228387678027/500000000000000000:ℚ) (6827381675863,6831303634075), powerIntervalFromScaled (393324722917477073/500000000000000000:ℚ) (7024597569544,7028331644011)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (37/128:ℚ) (711070132200,719950303905)⟩ ![
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1578392899837,1592133083895), powerIntervalFromScaled (87891533719/205579776000:ℚ) (1636661905930,1650628378945)⟩,⟨powerIntervalFromScaled (438358373405422933/500000000000000000:ℚ) (8239600270219,8242001397477), powerIntervalFromScaled (4448320211391191/5000000000000000:ℚ) (8419301378521,8421481464173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3006714414072,3023726116650), powerIntervalFromScaled (59118326267/102789888000:ℚ) (3078320256252,3095395042856)⟩,⟨powerIntervalFromScaled (366120040209872933/500000000000000000:ℚ) (6321364118879,6325728352038), powerIntervalFromScaled (3734159454273691/5000000000000000:ℚ) (6507621936909,6511830209774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54974387921/102789888000:ℚ) (2636861510021,2653415249892), powerIntervalFromScaled (37143996509/68526592000:ℚ) (2713206360969,2729873556208)⟩,⟨powerIntervalFromScaled (384396114542272933/500000000000000000:ℚ) (6791180889528,6795136412432), powerIntervalFromScaled (3919085906299191/5000000000000000:ℚ) (6987407791415,6991177939862)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/128:ℚ) (711070132200,719950303905), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (87891533719/205579776000:ℚ) (1636661905930,1650628378945), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749)⟩,⟨powerIntervalFromScaled (175095588720807411/200000000000000000:ℚ) (8222471621466,8224893512367), powerIntervalFromScaled (888382886248297991/1000000000000000000:ℚ) (8401464321007,8403666606884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59118326267/102789888000:ℚ) (3078320256252,3095395042856), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579)⟩,⟨powerIntervalFromScaled (145941354704207411/200000000000000000:ℚ) (6289204631224,6293594964015), powerIntervalFromScaled (744217051216097991/1000000000000000000:ℚ) (6474117350758,6478354276171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37143996509/68526592000:ℚ) (2713206360969,2729873556208), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2790708197180,2807480236697)⟩,⟨powerIntervalFromScaled (153150780101847411/200000000000000000:ℚ) (6751718397222,6755710178466), powerIntervalFromScaled (780728440744397991/1000000000000000000:ℚ) (6946922490766,6950731571504)⟩⟩]))

private theorem firstLRLRRLChecked : firstLRLRRL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def firstLRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1696052747623,1710239805749), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1818209676055,1832819996965)⟩,⟨powerIntervalFromScaled (86780145188295097/100000000000000000:ℚ) (8116585693914,8119134746815), powerIntervalFromScaled (22277859309377797/25000000000000000:ℚ) (8439508409555,8441663276676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3298511196919,3315731694606)⟩,⟨powerIntervalFromScaled (71951028211885097/100000000000000000:ℚ) (6160296695295,6164789150979), powerIntervalFromScaled (18640939125030297/25000000000000000:ℚ) (6492311867921,6496533265954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2790708197180,2807480236697), powerIntervalFromScaled (19313605097/34263296000:ℚ) (2949190765000,2966145993805)⟩,⟨powerIntervalFromScaled (75446885219895097/100000000000000000:ℚ) (6605792901591,6609915732007), powerIntervalFromScaled (19541220685485297/25000000000000000:ℚ) (6958978462393,6962775986616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1818209676055,1832819996965), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788)⟩,⟨powerIntervalFromScaled (863836808380029061/1000000000000000000:ℚ) (8062071788267,8064685500886), powerIntervalFromScaled (887011513903434071/1000000000000000000:ℚ) (8382384656366,8384610626030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3298511196919,3315731694606), powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227)⟩,⟨powerIntervalFromScaled (713118343936129061/1000000000000000000:ℚ) (6079924913690,6084478993739), powerIntervalFromScaled (738981361817034071/1000000000000000000:ℚ) (6407198038929,6411491410910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19313605097/34263296000:ℚ) (2949190765000,2966145993805), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3112324869752,3129426861862)⟩,⟨powerIntervalFromScaled (746883244472629061/1000000000000000000:ℚ) (6508280498322,6512488205394), powerIntervalFromScaled (773913405008934071/1000000000000000000:ℚ) (6857862443964,6861755917141)⟩⟩])

private theorem firstLRLRRRChecked : firstLRLRRR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split firstLRLRRL firstLRLRRR

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split firstLRLRRLChecked firstLRLRRRChecked

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1944882817678,1959891222788), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2076090777418,2091470558577)⟩,⟨powerIntervalFromScaled (214715951327752167/250000000000000000:ℚ) (7993859636445,7996553475692), powerIntervalFromScaled (881903678870263523/1000000000000000000:ℚ) (8311442710854,8313756167804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3604683807854,3621993040496)⟩,⟨powerIntervalFromScaled (176452889279777167/250000000000000000:ℚ) (5988465355453,5993087616772), powerIntervalFromScaled (731412403086063523/1000000000000000000:ℚ) (6310851249012,6315224041212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3112324869752,3129426861862), powerIntervalFromScaled (60907242661/102789888000:ℚ) (3280125822759,3297336861957)⟩,⟨powerIntervalFromScaled (184569293743252167/250000000000000000:ℚ) (6398214578267,6402515448053), powerIntervalFromScaled (765159473662863523/1000000000000000000:ℚ) (6744006473560,6748005300119)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (454894867933,461542740410), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2076090777418,2091470558577), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2211851662906,2227574618101)⟩,⟨powerIntervalFromScaled (85288482489660471/100000000000000000:ℚ) (7912095366158,7914884097792), powerIntervalFromScaled (437896816401984799/500000000000000000:ℚ) (8226835499081,8229252105101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3604683807854,3621993040496), powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640)⟩,⟨powerIntervalFromScaled (69759308004270471/100000000000000000:ℚ) (5886126611761,5890822672991), powerIntervalFromScaled (361467164880184799/500000000000000000:ℚ) (6203489351852,6207948037288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60907242661/102789888000:ℚ) (3280125822759,3297336861957), powerIntervalFromScaled (10398409391/17131648000:ℚ) (3452608606329,3469889710467)⟩,⟨powerIntervalFromScaled (72865331566000471/100000000000000000:ℚ) (6275846819618,6280247920585), powerIntervalFromScaled (377695064134934799/500000000000000000:ℚ) (6617667452460,6621779798584)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2211851662906,2227574618101), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558)⟩,⟨powerIntervalFromScaled (831382359152782431/1000000000000000000:ℚ) (7620281172459,7623398123888), powerIntervalFromScaled (874612783529191743/1000000000000000000:ℚ) (8210516028344,8212952380248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356)⟩,⟨powerIntervalFromScaled (671897449572982431/1000000000000000000:ℚ) (5569832564869,5574739591481), powerIntervalFromScaled (719479393056391743/1000000000000000000:ℚ) (6159907485566,6164400243490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10398409391/17131648000:ℚ) (3452608606329,3469889710467), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3811678037308,3828977376577)⟩,⟨powerIntervalFromScaled (699826742350882431/1000000000000000000:ℚ) (5913884814670,5918561121025), powerIntervalFromScaled (750537089186891743/1000000000000000000:ℚ) (6555192367307,6559359513559)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2497102319214,2513421208558), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607)⟩,⟨powerIntervalFromScaled (156249988645226319/200000000000000000:ℚ) (6953752730872,6957555268193), powerIntervalFromScaled (864533305208774469/1000000000000000000:ℚ) (8071640101810,8074242505296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044)⟩,⟨powerIntervalFromScaled (122908283896486319/200000000000000000:ℚ) (4884399071283,4889668345810), powerIntervalFromScaled (705136785201074469/1000000000000000000:ℚ) (5980041623121,5984670059017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3811678037308,3828977376577), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4586624840599,4603439634034)⟩,⟨powerIntervalFromScaled (126983125516686319/200000000000000000:ℚ) (5124571230549,5129729072760), powerIntervalFromScaled (733075733399374469/1000000000000000000:ℚ) (6331983980639,6336339540961)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3122986316128,3140096477607), powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176)⟩,⟨powerIntervalFromScaled (652308948344198363/1000000000000000000:ℚ) (5332505658502,5337553319344), powerIntervalFromScaled (407695684193712769/500000000000000000:ℚ) (7405556010188,7408903782034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (324314937887862769/500000000000000000:ℚ) (5288302183293,5293374303928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4586624840599,4603439634034), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (334513757970162769/500000000000000000:ℚ) (5534854830563,5539783555549)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4599719491298,4616520500176), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8476801223295,8483380337315)⟩,⟨powerIntervalFromScaled (558703932537/2000000000000:ℚ) (1530743943571,1535073136907), powerIntervalFromScaled (181849297425372833/250000000000000000:ℚ) (6259931086507,6264344961857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114)⟩,⟨powerIntervalFromScaled (518081680443/5000000000000:ℚ) (355637530458,357427500799), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036)⟩,⟨powerIntervalFromScaled (102194390241/2500000000000:ℚ) (90474899306,91117759655), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8476801223295,8483380337315), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (134857870150998929/250000000000000000:ℚ) (4031727217491,4037241972782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90788076042648929/250000000000000000:ℚ) (2252078491997,2257135992740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10863875574866,10868122439036), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (479295759864434071/1000000000000000000:ℚ) (3388011701260,3393534114067)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13603429082034,13623190004996), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16644332811793,16684381069850)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (70779614989467783/250000000000000000:ℚ) (1561214640254,1565583575132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (101353030022717783/250000000000000000:ℚ) (2648148617185,2653448634433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19982474447839,20047832411693)⟩,⟨powerIntervalFromScaled (117819895280550969/1000000000000000000:ℚ) (429649404026,431689059208), powerIntervalFromScaled (154865898535542783/250000000000000000:ℚ) (4942082916952,4947327016616)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16644332811793,16684381069850), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18286678792215,18338817203557)⟩,⟨powerIntervalFromScaled (679214497213221/25000000000000000:ℚ) (49592872909,49990455864), powerIntervalFromScaled (291797045215142599/1000000000000000000:ℚ) (1632151824613,1636609837595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369)⟩,⟨powerIntervalFromScaled (3714388111953221/25000000000000000:ℚ) (604444405924,607002000972), powerIntervalFromScaled (398542570596342599/1000000000000000000:ℚ) (2582375518293,2587641827393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19982474447839,20047832411693), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21787608987226,21867790307700)⟩,⟨powerIntervalFromScaled (9024568587328221/25000000000000000:ℚ) (2232305506604,2237348292303), powerIntervalFromScaled (644694355629442599/1000000000000000000:ℚ) (5241148285081,5246245885439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18286678792215,18338817203557), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461)⟩,⟨powerIntervalFromScaled (22044169599201279/250000000000000000:ℚ) (280465264457,281977621837), powerIntervalFromScaled (186143469176621949/500000000000000000:ℚ) (2335939910914,2341056942724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570)⟩,⟨powerIntervalFromScaled (48526197553076279/250000000000000000:ℚ) (895786054756,899044053994), powerIntervalFromScaled (230785487482071949/500000000000000000:ℚ) (3205239019193,3210731434716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21787608987226,21867790307700), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23675407896100,23771852351622)⟩,⟨powerIntervalFromScaled (109567424474476279/250000000000000000:ℚ) (2969966561932,2975397128043), powerIntervalFromScaled (370913152134671949/500000000000000000:ℚ) (6443532670834,6447795524172)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20010873351347,20076458692461), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21817335108137,21897766654705)⟩,⟨powerIntervalFromScaled (36816460533056493/250000000000000000:ℚ) (596619330125,599155562695), powerIntervalFromScaled (225522925234694931/500000000000000000:ℚ) (3098255608019,3103723241552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725)⟩,⟨powerIntervalFromScaled (58957822772731493/250000000000000000:ℚ) (1193050168072,1196873106848), powerIntervalFromScaled (260469650935694931/500000000000000000:ℚ) (3829976809233,3835511877672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23675407896100,23771852351622), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25646260991610,25760448283865)⟩,⟨powerIntervalFromScaled (128429824151881493/250000000000000000:ℚ) (3752112248379,3757650924546), powerIntervalFromScaled (418657006692694931/500000000000000000:ℚ) (7700429416998,7703457867621)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21817335108137,21897766654705), powerIntervalFromScaled (25246459837/17131648000:ℚ) (22751542853222,22839935141710)⟩,⟨powerIntervalFromScaled (66856796467883097/250000000000000000:ℚ) (1435553872295,1439752940333), powerIntervalFromScaled (431678191745759363/1000000000000000000:ℚ) (2904462813466,2909871258277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151)⟩,⟨powerIntervalFromScaled (84182960968208097/250000000000000000:ℚ) (2015139110634,2020002386619), powerIntervalFromScaled (491148216089859363/1000000000000000000:ℚ) (3512029242262,3517563506820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25646260991610,25760448283865), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26662951104234,26786576857251)⟩,⟨powerIntervalFromScaled (162579943554708097/250000000000000000:ℚ) (5308591401323,5313652363724), powerIntervalFromScaled (826342363299859363/1000000000000000000:ℚ) (7552392540660,7555583464990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (22751542853222,22839935141710), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442)⟩,⟨powerIntervalFromScaled (297801099290444223/1000000000000000000:ℚ) (1681815393551,1686332993590), powerIntervalFromScaled (93469514758720247/200000000000000000:ℚ) (3264448339187,3269952148035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151), powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221)⟩,⟨powerIntervalFromScaled (356759275845844223/1000000000000000000:ℚ) (2193974294540,2198987800837), powerIntervalFromScaled (103181262474300247/200000000000000000:ℚ) (3775644100090,3781181940028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26662951104234,26786576857251), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27700545115321,27833993700253)⟩,⟨powerIntervalFromScaled (688941924391644223/1000000000000000000:ℚ) (5779012822205,5783783260171), powerIntervalFromScaled (174085672794940247/200000000000000000:ℚ) (8152770567640,8155276397057)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23706467615798,23803185798442), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24682157668585,24787571847221)⟩,⟨powerIntervalFromScaled (65534695539939813/200000000000000000:ℚ) (1935868536981,1940657694694), powerIntervalFromScaled (251268904305542781/500000000000000000:ℚ) (3632541636153,3638081100592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712)⟩,⟨powerIntervalFromScaled (75161114356699813/200000000000000000:ℚ) (2368504232401,2373643149650), powerIntervalFromScaled (269847812430092781/500000000000000000:ℚ) (4034633012049,4040147361935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27700545115321,27833993700253), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28759088248510,28902748710461)⟩,⟨powerIntervalFromScaled (145416245530399813/200000000000000000:ℚ) (6255929731439,6260346808816), powerIntervalFromScaled (457027747467542781/500000000000000000:ℚ) (8761195991395,8762939711834)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24682157668585,24787571847221), powerIntervalFromScaled (158894827447/102789888000:ℚ) (25177804541974,25287707033540)⟩,⟨powerIntervalFromScaled (391464063396792689/1000000000000000000:ℚ) (2515158956429,2520388211042), powerIntervalFromScaled (486697981675482257/1000000000000000000:ℚ) (3465297001677,3470827586858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580)⟩,⟨powerIntervalFromScaled (428288861119892689/1000000000000000000:ℚ) (2870963778004,2876360053532), powerIntervalFromScaled (517971177679482257/1000000000000000000:ℚ) (3797904868195,3803441713924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28759088248510,28902748710461), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29296229674916,29445143410325)⟩,⟨powerIntervalFromScaled (799157121389292689/1000000000000000000:ℚ) (7189587175162,7193157662274), powerIntervalFromScaled (902441619353982257/1000000000000000000:ℚ) (8597860558242,8599815296716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (158894827447/102789888000:ℚ) (25177804541974,25287707033540), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233)⟩,⟨powerIntervalFromScaled (203301487551863277/500000000000000000:ℚ) (2659604375968,2664910010965), powerIntervalFromScaled (503334565756113283/1000000000000000000:ℚ) (3641020719017,3646560320402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098)⟩,⟨powerIntervalFromScaled (218796587392763277/500000000000000000:ℚ) (2963222006868,2968650396525), powerIntervalFromScaled (528600082442613283/1000000000000000000:ℚ) (3913153297467,3918681881907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29296229674916,29445143410325), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29838625022615,29992891016566)⟩,⟨powerIntervalFromScaled (409222744198963277/500000000000000000:ℚ) (7446414247243,7449718811007), powerIntervalFromScaled (923309104589413283/1000000000000000000:ℚ) (8892040233460,8893611606775)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25678660475085,25793145628233), powerIntervalFromScaled (161861254817/102789888000:ℚ) (26184731279081,26303894041048)⟩,⟨powerIntervalFromScaled (421614129737873587/1000000000000000000:ℚ) (2805358347236,2810729079106), powerIntervalFromScaled (519846448507943939/1000000000000000000:ℚ) (3818157975157,3823693745746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098), powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764)⟩,⟨powerIntervalFromScaled (446648838461973587/1000000000000000000:ℚ) (3053907862544,3059363603819), powerIntervalFromScaled (538981014779543939/1000000000000000000:ℚ) (4026773287354,4032288726530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29838625022615,29992891016566), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30386279750114,30545997554233)⟩,⟨powerIntervalFromScaled (837610584490873587/1000000000000000000:ℚ) (7704443722581,7707467707469), powerIntervalFromScaled (944056799826443939/1000000000000000000:ℚ) (9187657293368,9188828693535)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (161861254817/102789888000:ℚ) (26184731279081,26303894041048), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26696022718020,26819958630366)⟩,⟨powerIntervalFromScaled (13640525639164661/31250000000000000:ℚ) (2952302412479,2957727229391), powerIntervalFromScaled (536232831525343707/1000000000000000000:ℚ) (3996592880934,4002112287979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085)⟩,⟨powerIntervalFromScaled (14232967283070911/31250000000000000:ℚ) (3142930538622,3148409186111), powerIntervalFromScaled (549112966397243707/1000000000000000000:ℚ) (4138668233304,4144166011339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30386279750114,30545997554233), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30939199274688,31104469003384)⟩,⟨powerIntervalFromScaled (13385182305571393/15625000000000000:ℚ) (7963576622314,7966305754084), powerIntervalFromScaled (964683868827143707/1000000000000000000:ℚ) (9484609572351,9485364801086)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26696022718020,26819958630366), powerIntervalFromScaled (3231915337/2015488000:ℚ) (27212540509666,27341345704076)⟩,⟨powerIntervalFromScaled (225625177071735967/500000000000000000:ℚ) (3100323190460,3105791355016), powerIntervalFromScaled (276246466001475983/500000000000000000:ℚ) (4176213852180,4181704678095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022)⟩,⟨powerIntervalFromScaled (232005317591785967/500000000000000000:ℚ) (3230202811291,3235700229433), powerIntervalFromScaled (279497473348775983/500000000000000000:ℚ) (4248744900822,4254220862422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30939199274688,31104469003384), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31497388973040,31668311299793)⟩,⟨powerIntervalFromScaled (437784004905135967/500000000000000000:ℚ) (8223716561160,8226136944729), powerIntervalFromScaled (492594745787325983/500000000000000000:ℚ) (9782797388844,9783120655438)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546)⟩ ![
    ⟨⟨powerIntervalFromScaled (3231915337/2015488000:ℚ) (27212540509666,27341345704076), powerIntervalFromScaled (331138578059/205579776000:ℚ) (27472761062089,27604037130198)⟩,⟨powerIntervalFromScaled (242234864348135063/500000000000000000:ℚ) (3441973456310,3447501851156), powerIntervalFromScaled (135555885792407281/250000000000000000:ℚ) (4062476011503,4067986317544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022), powerIntervalFromScaled (649651937/403097600:ℚ) (27505118069107,27636702199614)⟩,⟨powerIntervalFromScaled (245455347180935063/500000000000000000:ℚ) (3509529943996,3515064035573), powerIntervalFromScaled (136372512527807281/250000000000000000:ℚ) (4098544730807,4104049371740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31497388973040,31668311299793), powerIntervalFromScaled (354679033867/205579776000:ℚ) (31778461806667,31952248358714)⟩,⟨powerIntervalFromScaled (456477287516835063/500000000000000000:ℚ) (8745670624358,8747434600658), powerIntervalFromScaled (244261166505307281/250000000000000000:ℚ) (9664003269275,9664500284190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (331138578059/205579776000:ℚ) (27472761062089,27604037130198), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (245948053104337231/500000000000000000:ℚ) (3519902563691,3525437355689), powerIntervalFromScaled (275054407298880057/500000000000000000:ℚ) (4149719102813,4155214887627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27505118069107,27636702199614), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (247565903455237231/500000000000000000:ℚ) (3554031032700,3559567805328), powerIntervalFromScaled (275054407298880057/500000000000000000:ℚ) (4149719102813,4155214887627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (31778461806667,31952248358714), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (461233090333237231/500000000000000000:ℚ) (8880095736114,8881682963292), powerIntervalFromScaled (493527848060180057/500000000000000000:ℚ) (9810081837437,9810364890745)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T7Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T7Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (433023365904,439453256137), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (236673424204244931/500000000000000000:ℚ) (3326306528107,3331820514008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (332295980713,337649635380)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (1017471559/3212184000:ℚ) (864047404631,874038074064)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (253378212868894931/500000000000000000:ℚ) (3677508068672,3683047921189)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1440325084512,1453487877317), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2183070521722,2198724084242)⟩,⟨powerIntervalFromScaled (73754097687776279/250000000000000000:ℚ) (1658721877060,1663212048029), powerIntervalFromScaled (569262816408242599/1000000000000000000:ℚ) (4364096393298,4369544890644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (332295980713,337649635380), powerIntervalFromScaled (649651937/2141456000:ℚ) (788132923442,797590099201)⟩,⟨powerIntervalFromScaled (108782447313801279/250000000000000000:ℚ) (2938705013719,2944125296734), powerIntervalFromScaled (680065726788142599/1000000000000000000:ℚ) (5669770216676,5674613433986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (864047404631,874038074064), powerIntervalFromScaled (536919011/1284873600:ℚ) (1558953065093,1572615516737)⟩,⟨powerIntervalFromScaled (89406811875401279/250000000000000000:ℚ) (2201834421478,2206854013380), powerIntervalFromScaled (626890584396342599/1000000000000000000:ℚ) (5029530853966,5034734861405)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2183070521722,2198724084242), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938)⟩,⟨powerIntervalFromScaled (400528552813650969/1000000000000000000:ℚ) (2601335959119,2606612241223), powerIntervalFromScaled (162938325200167783/250000000000000000:ℚ) (5325822083148,5330873477790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (788132923442,797590099201), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (564568818573050969/1000000000000000000:ℚ) (4311240126554,4316701785328), powerIntervalFromScaled (197811765157167783/250000000000000000:ℚ) (7085102273755,7088777027039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1558953065093,1572615516737), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (462368610874050969/1000000000000000000:ℚ) (3213393987462,3218888069273), powerIntervalFromScaled (178541261615892783/250000000000000000:ℚ) (6093062902591,6097607017871)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222)⟩,⟨powerIntervalFromScaled (126430557436076071/250000000000000000:ℚ) (3666468126666,3672007960924), powerIntervalFromScaled (624730793101418553/1000000000000000000:ℚ) (5004050057320,5009265984807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519)⟩,⟨powerIntervalFromScaled (169965762578651071/250000000000000000:ℚ) (5667283615621,5672128452935), powerIntervalFromScaled (788385032956918553/1000000000000000000:ℚ) (7047418387195,7051130178895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3015099188139,3032118688217)⟩,⟨powerIntervalFromScaled (141264132061201071/250000000000000000:ℚ) (4316722314079,4322182652875), powerIntervalFromScaled (686489892133318553/1000000000000000000:ℚ) (5748768001070,5753558902049)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3608152155361,3625461673222), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162)⟩,⟨powerIntervalFromScaled (54223401733939091/100000000000000000:ℚ) (4062591503731,4068101792399), powerIntervalFromScaled (601328432147863913/1000000000000000000:ℚ) (4730631972345,4735963315417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1869277815759,1884053467519), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2097435363260,2112871799723)⟩,⟨powerIntervalFromScaled (72094042728329091/100000000000000000:ℚ) (6178325500794,6182803915810), powerIntervalFromScaled (775215866108063913/1000000000000000000:ℚ) (6874854744904,6878732249877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3015099188139,3032118688217), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3307317997281,3324542855012)⟩,⟨powerIntervalFromScaled (59977332175439091/100000000000000000:ℚ) (4712638197251,4717976316837), powerIntervalFromScaled (660633728870063913/1000000000000000000:ℚ) (5432960720019,5437950752466)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3882652249791,3899935899162), powerIntervalFromScaled (13408164853/20557977600:ℚ) (4023911946720,4041146354523)⟩,⟨powerIntervalFromScaled (111306211279971407/200000000000000000:ℚ) (4221212707170,4226694532226), powerIntervalFromScaled (587146270480771391/1000000000000000000:ℚ) (4567350867879,4572739882527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2097435363260,2112871799723), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2216752149272,2232486743539)⟩,⟨powerIntervalFromScaled (147479403499651407/200000000000000000:ℚ) (6386991905009,6391302114850), powerIntervalFromScaled (765667959133871391/1000000000000000000:ℚ) (6750603243754,6754596044579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3307317997281,3324542855012), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3458814271993,3476097130342)⟩,⟨powerIntervalFromScaled (122607195763591407/200000000000000000:ℚ) (4866799938892,4872076690734), powerIntervalFromScaled (644679695731771391/1000000000000000000:ℚ) (5240972888986,5246070582931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1350357851361,1363111160289), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (4023911946720,4041146354523), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533)⟩,⟨powerIntervalFromScaled (555472032112069759/1000000000000000000:ℚ) (4209396517154,4214880775920), powerIntervalFromScaled (117140345359539081/200000000000000000:ℚ) (4550823058403,4556217426508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2216752149272,2232486743539), powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662)⟩,⟨powerIntervalFromScaled (738414642199169759/1000000000000000000:ℚ) (6399967959416,6404267367277), powerIntervalFromScaled (153283541308499081/200000000000000000:ℚ) (6760333764567,6764317659486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3458814271993,3476097130342), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3613914974787,3631224931947)⟩,⟨powerIntervalFromScaled (610850824370669759/1000000000000000000:ℚ) (4841290969303,4846578389082), powerIntervalFromScaled (128442298854079081/200000000000000000:ℚ) (5211469312563,5216582623215)⟩⟩])))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4167852560528,4185012854533), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4314479848406,4331540663786)⟩,⟨powerIntervalFromScaled (553562909299483611/1000000000000000000:ℚ) (4188122091430,4193610606065), powerIntervalFromScaled (116681154844781793/200000000000000000:ℚ) (4524593371292,4529996049861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2339576803583,2355586753662), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2465920891790,2482182435299)⟩,⟨powerIntervalFromScaled (738498732148183611/1000000000000000000:ℚ) (6401040594471,6405339107641), powerIntervalFromScaled (153246669983681793/200000000000000000:ℚ) (6757940694315,6761926781456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3613914974787,3631224931947), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3772629769170,3789935102608)⟩,⟨powerIntervalFromScaled (607723465417283611/1000000000000000000:ℚ) (4804857771086,4810160076512), powerIntervalFromScaled (127759906559601793/200000000000000000:ℚ) (5170772543882,5175906983438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1130620735515,1142250791101), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4314479848406,4331540663786), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593)⟩,⟨powerIntervalFromScaled (550806023379031331/1000000000000000000:ℚ) (4157461606959,4162955968892), powerIntervalFromScaled (580261056321007863/1000000000000000000:ℚ) (4488746086515,4494159752545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2465920891790,2482182435299), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812)⟩,⟨powerIntervalFromScaled (737651104257131331/1000000000000000000:ℚ) (6390231054904,6394538572008), powerIntervalFromScaled (765116951982607863/1000000000000000000:ℚ) (6743454917733,6747454247665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3772629769170,3789935102608), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3934968148748,3952236327862)⟩,⟨powerIntervalFromScaled (603655887752131331/1000000000000000000:ℚ) (4757603376822,4762924369687), powerIntervalFromScaled (634446064244607863/1000000000000000000:ℚ) (5118994512811,5124155137573)⟩⟩])

private theorem secondLRLRLLChecked : secondLRLRLL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (43/128:ℚ) (979333419698,990074762287)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4463799486147,4480734971593), powerIntervalFromScaled (141889406971/205579776000:ℚ) (4539470688245,4556333664086)⟩,⟨powerIntervalFromScaled (554830546791633143/1000000000000000000:ℚ) (4202244232888,4207729940533), powerIntervalFromScaled (285435800489688119/500000000000000000:ℚ) (4382259384514,4387703136278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2595795730570,2612284162812), powerIntervalFromScaled (649651937/1209292800:ℚ) (2662060652604,2678652975231)⟩,⟨powerIntervalFromScaled (742598615677133143/1000000000000000000:ℚ) (6453407727435,6457662233079), powerIntervalFromScaled (378835988268538119/500000000000000000:ℚ) (6647108161497,6651194375750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3934968148748,3952236327862), powerIntervalFromScaled (22330214183/34263296000:ℚ) (4017499104838,4034736258645)⟩,⟨powerIntervalFromScaled (606990287335733143/1000000000000000000:ℚ) (4796329144087,4801634874181), powerIntervalFromScaled (311877367359638119/500000000000000000:ℚ) (4992548327610,4997769571800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/128:ℚ) (979333419698,990074762287), powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635)⟩ ![
    ⟨⟨powerIntervalFromScaled (141889406971/205579776000:ℚ) (4539470688245,4556333664086), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4615817070576,4632600894241)⟩,⟨powerIntervalFromScaled (552780169707557297/1000000000000000000:ℚ) (4179409577379,4184899788042), powerIntervalFromScaled (35543951801087863/62500000000000000:ℚ) (4357784384295,4363234504224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1209292800:ℚ) (2662060652604,2678652975231), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2729212398919,2745902090194)⟩,⟨powerIntervalFromScaled (741450050112257297/1000000000000000000:ℚ) (6438723503518,6442990413958), powerIntervalFromScaled (47277764523844113/62500000000000000:ℚ) (6631262437958,6635362741453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22330214183/34263296000:ℚ) (4017499104838,4034736258645), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4100939443525,4118137141865)⟩,⟨powerIntervalFromScaled (604226544945157297/1000000000000000000:ℚ) (4764223859043,4769542276108), powerIntervalFromScaled (38806274197381613/62500000000000000:ℚ) (4958961834512,4964198375695)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (931459021168,941896883635), powerIntervalFromScaled (41/128:ℚ) (884855550494,894986821765)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4615817070576,4632600894241), powerIntervalFromScaled (144120195097/205579776000:ℚ) (4692839320788,4709537290537)⟩,⟨powerIntervalFromScaled (110103900255132937/200000000000000000:ℚ) (4154279218870,4159774168275), powerIntervalFromScaled (283162008684371057/500000000000000000:ℚ) (4330980188875,4336437045711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2729212398919,2745902090194), powerIntervalFromScaled (18839906173/34263296000:ℚ) (2797252318970,2814032744120)⟩,⟨powerIntervalFromScaled (148013991183472937/200000000000000000:ℚ) (6421093411426,6425375148718), powerIntervalFromScaled (377492242267221057/500000000000000000:ℚ) (6612438169668,6616555136787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4100939443525,4118137141865), powerIntervalFromScaled (68289946423/102789888000:ℚ) (4185290306472,4202440021542)⟩,⟨powerIntervalFromScaled (120245845635032937/200000000000000000:ℚ) (4729483452979,4734815231668), powerIntervalFromScaled (308905890036921057/500000000000000000:ℚ) (4922700818624,4927953490743)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/128:ℚ) (884855550494,894986821765), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (144120195097/205579776000:ℚ) (4692839320788,4709537290537), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157)⟩,⟨powerIntervalFromScaled (109609776676136543/200000000000000000:ℚ) (4126870609078,4132370466026), powerIntervalFromScaled (3523339663647181/6250000000000000:ℚ) (4301865271371,4307329163074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/34263296000:ℚ) (2797252318970,2814032744120), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838)⟩,⟨powerIntervalFromScaled (147691723002516543/200000000000000000:ℚ) (6400528860895,6404827800939), powerIntervalFromScaled (4708081539783431/6250000000000000:ℚ) (6590647587646,6594783743605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68289946423/102789888000:ℚ) (4185290306472,4202440021542), powerIntervalFromScaled (574496653/856582400:ℚ) (4270552825841,4287645932914)⟩,⟨powerIntervalFromScaled (119599727560996543/200000000000000000:ℚ) (4692130666624,4697476383382), powerIntervalFromScaled (3840557797594681/6250000000000000:ℚ) (4883788823235,4889058358635)⟩⟩]))

private theorem secondLRLRLRChecked : secondLRLRLR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) true)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split secondLRLRLL secondLRLRLR

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLRLLChecked secondLRLRLRChecked

private def secondLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (39/128:ℚ) (795445405359,804955424234)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4770538121876,4787143477157), powerIntervalFromScaled (146350983223/205579776000:ℚ) (4848914152251,4865420074046)⟩,⟨powerIntervalFromScaled (545368666894591117/1000000000000000000:ℚ) (4097202592021,4102707452336), powerIntervalFromScaled (560934604895470929/1000000000000000000:ℚ) (4270459497477,4275930645165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2866181748628,2883046160838), powerIntervalFromScaled (57819022393/102789888000:ℚ) (2936002010473,2952943551862)⟩,⟨powerIntervalFromScaled (736616319112991117/1000000000000000000:ℚ) (6377042696635,6381361161901), powerIntervalFromScaled (751370242220270929/1000000000000000000:ℚ) (6565904364766,6570062178321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4270552825841,4287645932914), powerIntervalFromScaled (69589250297/102789888000:ℚ) (4356728124461,4373755902582)⟩,⟨powerIntervalFromScaled (594535084040991117/1000000000000000000:ℚ) (4652189908545,4657550034128), powerIntervalFromScaled (610933134498970929/1000000000000000000:ℚ) (4842251059055,4847538080976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (795445405359,804955424234), powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086)⟩ ![
    ⟨⟨powerIntervalFromScaled (146350983223/205579776000:ℚ) (4848914152251,4865420074046), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4927968085809,4944367696972)⟩,⟨powerIntervalFromScaled (271239606033678027/500000000000000000:ℚ) (4065295415825,4070805296342), powerIntervalFromScaled (278962596834427073/500000000000000000:ℚ) (4236784137278,4242262679206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57819022393/102789888000:ℚ) (2936002010473,2952943551862), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3006714414072,3023726116650)⟩,⟨powerIntervalFromScaled (367271685049778027/500000000000000000:ℚ) (6350649204506,6354989456782), powerIntervalFromScaled (374608203923327073/500000000000000000:ℚ) (6538223622172,6542405498354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69589250297/102789888000:ℚ) (4356728124461,4373755902582), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4443817315993,4460770948675)⟩,⟨powerIntervalFromScaled (295419443448528027/500000000000000000:ℚ) (4609687274048,4615062166059), powerIntervalFromScaled (303571898223927073/500000000000000000:ℚ) (4798114422822,4803419437923)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (752630519966,761826524086), powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4927968085809,4944367696972), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492)⟩,⟨powerIntervalFromScaled (265675869178072933/500000000000000000:ℚ) (3943168748506,3948694336925), powerIntervalFromScaled (559252268260397991/1000000000000000000:ℚ) (4251623590378,4257098923382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3006714414072,3023726116650), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579)⟩,⟨powerIntervalFromScaled (362492217023722933/500000000000000000:ℚ) (6229396648851,6233834861472), powerIntervalFromScaled (751377635434097991/1000000000000000000:ℚ) (6565999445728,6570157176328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4443817315993,4460770948675), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4620741787552,4637520301125)⟩,⟨powerIntervalFromScaled (289013777296422933/500000000000000000:ℚ) (4463341511421,4468762703603), powerIntervalFromScaled (607667345241997991/1000000000000000000:ℚ) (4804204786659,4809507355096)⟩⟩])

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (670759899961,679322760870), powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5088112335841,5104278463492), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5250976175172,5266880621587)⟩,⟨powerIntervalFromScaled (52439538942075097/100000000000000000:ℚ) (3867430162679,3872962644346), powerIntervalFromScaled (13797710338832797/25000000000000000:ℚ) (4169713085771,4175205151878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3150820821362,3167951506579), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3298511196919,3315731694606)⟩,⟨powerIntervalFromScaled (71951028211885097/100000000000000000:ℚ) (6160296695295,6164789150979), powerIntervalFromScaled (18640939125030297/25000000000000000:ℚ) (6492311867921,6496533265954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4620741787552,4637520301125), powerIntervalFromScaled (12139584997/17131648000:ℚ) (4801334972397,4817901971234)⟩,⟨powerIntervalFromScaled (56929325445605097/100000000000000000:ℚ) (4364439810877,4369888219549), powerIntervalFromScaled (14966136709555297/25000000000000000:ℚ) (4699601859271,4704944823850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (593872011480,601797207931), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5250976175172,5266880621587), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003)⟩,⟨powerIntervalFromScaled (516608035358529061/1000000000000000000:ℚ) (3783204485043,3788742009408), powerIntervalFromScaled (543734863991734071/1000000000000000000:ℚ) (4079151290083,4084659036659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3298511196919,3315731694606), powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227)⟩,⟨powerIntervalFromScaled (713118343936129061/1000000000000000000:ℚ) (6079924913690,6084478993739), powerIntervalFromScaled (738981361817034071/1000000000000000000:ℚ) (6407198038929,6411491410910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/17131648000:ℚ) (4801334972397,4817901971234), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405)⟩,⟨powerIntervalFromScaled (559633549318329061/1000000000000000000:ℚ) (4255890179633,4261364575583), powerIntervalFromScaled (588698984269234071/1000000000000000000:ℚ) (4585137710941,4590520863822)⟩⟩])

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5416564838684,5432178953003), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5755937247287,5770882957452)⟩,⟨powerIntervalFromScaled (122730641355877167/250000000000000000:ℚ) (3509654842498,3515188942783), powerIntervalFromScaled (270873113338684799/500000000000000000:ℚ) (4057214052958,4062725145295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3449795575520,3467075867227), powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640)⟩,⟨powerIntervalFromScaled (172490413626177167/250000000000000000:ℚ) (5791605745657,5796367593259), powerIntervalFromScaled (369211576496884799/500000000000000000:ℚ) (6400076518838,6404375836162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4985605465491,5001923813405), powerIntervalFromScaled (6394618467/8565824000:ℚ) (5365212098681,5380918823765)⟩,⟨powerIntervalFromScaled (132479744698052167/250000000000000000:ℚ) (3927530831772,3933058024166), powerIntervalFromScaled (292421081998334799/500000000000000000:ℚ) (4540997451048,4546394958951)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (392725744258,398740079201), powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5755937247287,5770882957452), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6106270143269,6120427532285)⟩,⟨powerIntervalFromScaled (470681726780082431/1000000000000000000:ℚ) (3298780669164,3304290342172), powerIntervalFromScaled (520204225091091743/1000000000000000000:ℚ) (3822025917017,3827561463865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3763185567634,3780492066640), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356)⟩,⟨powerIntervalFromScaled (671897449572982431/1000000000000000000:ℚ) (5569832564869,5574739591481), powerIntervalFromScaled (719479393056391743/1000000000000000000:ℚ) (6159907485566,6164400243490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/8565824000:ℚ) (5365212098681,5380918823765), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5759627875250,5774565790975)⟩,⟨powerIntervalFromScaled (505267900911082431/1000000000000000000:ℚ) (3661621574861,3667161385312), powerIntervalFromScaled (559276739951691743/1000000000000000000:ℚ) (4251897390889,4257372663953)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (282808663553,287582660245), powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6106270143269,6120427532285), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298)⟩,⟨powerIntervalFromScaled (82008275611406319/200000000000000000:ℚ) (2692769835438,2698091316610), powerIntervalFromScaled (503616522803274469/1000000000000000000:ℚ) (3644022821057,3649562463802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4091067519291,4108270304356), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044)⟩,⟨powerIntervalFromScaled (122908283896486319/200000000000000000:ℚ) (4884399071283,4889668345810), powerIntervalFromScaled (705136785201074469/1000000000000000000:ℚ) (5980041623121,5984670059017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5759627875250,5774565790975), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6593142113281,6606048657706)⟩,⟨powerIntervalFromScaled (86930945043246319/200000000000000000:ℚ) (2933984424577,2939403111441), powerIntervalFromScaled (538280749605174469/1000000000000000000:ℚ) (4019076103794,4024592587365)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (119239000699,121744465573), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6839974866308,6852182129298), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (221846256684712769/500000000000000000:ℚ) (3024206158927,3029653394263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4790601242245,4807181715044), powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272)⟩,⟨powerIntervalFromScaled (475942211934598363/1000000000000000000:ℚ) (3353182267308,3358700133452), powerIntervalFromScaled (324314937887862769/500000000000000000:ℚ) (5288302183293,5293374303928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6593142113281,6606048657706), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (269229659203298363/1000000000000000000:ℚ) (1449816203819,1454035359402), powerIntervalFromScaled (234187894336062769/500000000000000000:ℚ) (3275023759366,3280529432207)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6366677768572,6380187864272), powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114)⟩,⟨powerIntervalFromScaled (518081680443/5000000000000:ℚ) (355637530458,357427500799), powerIntervalFromScaled (137675340493522833/250000000000000000:ℚ) (4156299046907,4161793623874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12171153229966,12182438796835), powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (246226186457634071/1000000000000000000:ℚ) (1271240579674,1275192252477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10239592987629,10240736639114), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12532427093010,12545778536777)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (244703725559016389/1000000000000000000:ℚ) (1259689464757,1263622587017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12854274451967,12869507983459), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15425762236230,15457333919105)⟩,⟨powerIntervalFromScaled (16764420874783611/1000000000000000000:ℚ) (24368903441,24590545268), powerIntervalFromScaled (359185873419434071/1000000000000000000:ℚ) (2215971527603,2221001958739)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14303567649060,14327737049487), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555)⟩,⟨powerIntervalFromScaled (10811290493126071/250000000000000000:ℚ) (98290565509,98976618379), powerIntervalFromScaled (79711239965039081/200000000000000000:ℚ) (2582505486820,2587771864994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12532427093010,12545778536777), powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48549749808399081/200000000000000000:ℚ) (1244906451987,1248815600334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15425762236230,15457333919105), powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220)⟩,⟨powerIntervalFromScaled (38866155172376071/250000000000000000:ℚ) (646138633865,648807523831), powerIntervalFromScaled (112500584918339081/200000000000000000:ℚ) (4288042856653,4293509984531)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16618568246731,16658432783555), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144)⟩,⟨powerIntervalFromScaled (3143168706373329/15625000000000000:ℚ) (944131339890,947490227155), powerIntervalFromScaled (101016201421817783/250000000000000000:ℚ) (2635206879936,2640500460963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15071168863743,15100358275723), powerIntervalFromScaled (649651937/513949440:ℚ) (16433570105277,16472121053357)⟩,⟨powerIntervalFromScaled (725357170454579/15625000000000000:ℚ) (109101777738,109846041158), powerIntervalFromScaled (65473114577142783/250000000000000000:ℚ) (1392043175749,1396179633404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18246069290373,18297900031220), powerIntervalFromScaled (1041916289/755808000:ℚ) (19750279574328,19813785681524)⟩,⟨powerIntervalFromScaled (2843069543531977/7812500000000000:ℚ) (2259023658878,2264086266054), powerIntervalFromScaled (149014730281317783/250000000000000000:ℚ) (4669748899345,4675102753711)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17845028974519,17893844527144), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426)⟩,⟨powerIntervalFromScaled (885517262604119/3125000000000000:ℚ) (1563220091568,1567591610445), powerIntervalFromScaled (394132151161397619/1000000000000000000:ℚ) (2540428017300,2545671515414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16433570105277,16472121053357), powerIntervalFromScaled (649651937/503872000:ℚ) (17138163667426,17181769602293)⟩,⟨powerIntervalFromScaled (222218182982997/1562500000000000:ℚ) (566776965512,569230288910), powerIntervalFromScaled (259393417148097619/1000000000000000000:ℚ) (1372538366391,1376646095768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19750279574328,19813785681524), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20526023970959,20595766892988)⟩,⟨powerIntervalFromScaled (2961816150088863/6250000000000000:ℚ) (3331931325766,3337446150712), powerIntervalFromScaled (600793146217597619/1000000000000000000:ℚ) (4724435838608,4729769526806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18475581723405,18529156942426), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106)⟩,⟨powerIntervalFromScaled (303521242947950969/1000000000000000000:ℚ) (1729572071092,1734144885413), powerIntervalFromScaled (418428386842045117/1000000000000000000:ℚ) (2774217747912,2779575550042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17138163667426,17181769602293), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180)⟩,⟨powerIntervalFromScaled (169779437350050969/1000000000000000000:ℚ) (735568867978,738463091726), powerIntervalFromScaled (291536097949445117/1000000000000000000:ℚ) (1630004194298,1634459579659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20526023970959,20595766892988), powerIntervalFromScaled (122414859/85658240:ℚ) (21317573966191,21393824480622)⟩,⟨powerIntervalFromScaled (508565467703350969/1000000000000000000:ℚ) (3696844975887,3702384740300), powerIntervalFromScaled (640186778893645117/1000000000000000000:ℚ) (5187306827532,5192432740725)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19117713156175,19176240560106), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159)⟩,⟨powerIntervalFromScaled (161181724637084469/500000000000000000:ℚ) (1889876534888,1894620461098), powerIntervalFromScaled (441427331675342599/1000000000000000000:ℚ) (3001511306795,3006951747106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17858402257689,17907317671180), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18594322376175,18648805448892)⟩,⟨powerIntervalFromScaled (98216179712784469/500000000000000000:ℚ) (911639122576,914930627829), powerIntervalFromScaled (322795869748642599/1000000000000000000:ℚ) (1893608606462,1898356265338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21317573966191,21393824480622), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22124963450131,22207995791005)⟩,⟨powerIntervalFromScaled (271174765137884469/500000000000000000:ℚ) (4063865263630,4069375360363), powerIntervalFromScaled (678714903959942599/1000000000000000000:ℚ) (5653203817503,5658057796740)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19771445687219,19835120068159), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539)⟩,⟨powerIntervalFromScaled (364119905548167861/1000000000000000000:ℚ) (2260915039788,2265979032027), powerIntervalFromScaled (429431951562110783/1000000000000000000:ℚ) (2882247786986,2887648227063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18594322376175,18648805448892), powerIntervalFromScaled (69512757259/51394944000:ℚ) (18968174246674,19025539104568)⟩,⟨powerIntervalFromScaled (246407574443767861/1000000000000000000:ℚ) (1272619046125,1276572922085), powerIntervalFromScaled (315086771765010783/1000000000000000000:ℚ) (1827429487769,1832109292701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22124963450131,22207995791005), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22534608447390,22621135606536)⟩,⟨powerIntervalFromScaled (599471681839367861/1000000000000000000:ℚ) (4709150546596,4714489967700), powerIntervalFromScaled (674646421961810783/1000000000000000000:ℚ) (5603402215723,5608288106793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20102669283204,20168990902539), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522)⟩,⟨powerIntervalFromScaled (9325055675740721/25000000000000000:ℚ) (2342548072257,2347669600176), powerIntervalFromScaled (87896715745337559/200000000000000000:ℚ) (2982080584156,2987515001580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (18968174246674,19025539104568), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369)⟩,⟨powerIntervalFromScaled (6488818084415721/25000000000000000:ℚ) (1373779103942,1377888673157), powerIntervalFromScaled (65905768622277559/200000000000000000:ℚ) (1952021855932,1956826507298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22534608447390,22621135606536), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22948225789312,23038317600245)⟩,⟨powerIntervalFromScaled (15404903586205721/25000000000000000:ℚ) (4903766851664,4909027787206), powerIntervalFromScaled (138546671479797559/200000000000000000:ℚ) (5825878612252,5830616872081)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20436801417760,20505819813522), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822)⟩,⟨powerIntervalFromScaled (95387609802950911/250000000000000000:ℚ) (2421981412601,2427154811772), powerIntervalFromScaled (224601024194671949/500000000000000000:ℚ) (3079634291873,3085097049089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19345959910370,19406272457369), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19727683761014,19791010347158)⟩,⟨powerIntervalFromScaled (68116572118200911/250000000000000000:ℚ) (1475539627920,1479794480104), powerIntervalFromScaled (171871051911471949/500000000000000000:ℚ) (2077182163797,2082100163771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22948225789312,23038317600245), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23365819567692,23459546283033)⟩,⟨powerIntervalFromScaled (158173219091750911/250000000000000000:ℚ) (5098190176033,5103361100587), powerIntervalFromScaled (355297848705221949/500000000000000000:ℚ) (6048298567024,6052876459467)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20773844806117,20845609792822), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061)⟩,⟨powerIntervalFromScaled (194881562926674663/500000000000000000:ℚ) (2499091948357,2504311947878), powerIntervalFromScaled (458585774111711979/1000000000000000000:ℚ) (3174777573853,3180263488433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19727683761014,19791010347158), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20113350156698,20179757574967)⟩,⟨powerIntervalFromScaled (142573510671524663/500000000000000000:ℚ) (1577705134657,1582095202517), powerIntervalFromScaled (357725150402311979/1000000000000000000:ℚ) (2202721570110,2207741846220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23365819567692,23459546283033), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23787393843675,23884826132392)⟩,⟨powerIntervalFromScaled (324480301005424663/500000000000000000:ℚ) (5292270980551,5297340927707), powerIntervalFromScaled (728232006144811979/1000000000000000000:ℚ) (6270507177428,6274912570903)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21113802145059,21188363812061), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21284874383768,21360853259866)⟩,⟨powerIntervalFromScaled (410777521104993197/1000000000000000000:ℚ) (2699887479862,2705212281375), powerIntervalFromScaled (450310048044469129/1000000000000000000:ℚ) (3090820122587,3096285829267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20113350156698,20179757574967), powerIntervalFromScaled (8445475181/6046464000:ℚ) (20307663161236,20375636180496)⟩,⟨powerIntervalFromScaled (310732322268893197/1000000000000000000:ℚ) (1790383504673,1795023758133), powerIntervalFromScaled (351788340107469129/1000000000000000000:ℚ) (2149132800699,2154110773375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23787393843675,23884826132392), powerIntervalFromScaled (155343305981/102789888000:ℚ) (23999674929117,24098986634749)⟩,⟨powerIntervalFromScaled (678136690966593197/1000000000000000000:ℚ) (5646117402951,5650975963411), powerIntervalFromScaled (724123385532769129/1000000000000000000:ℚ) (6218511309722,6222958144076)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5064206951777,5080409451187), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21284874383768,21360853259866), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056)⟩,⟨powerIntervalFromScaled (207373062716098249/500000000000000000:ℚ) (2738362805794,2743705068638), powerIntervalFromScaled (454632928560659487/1000000000000000000:ℚ) (3134585893297,3140062556537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6046464000:ℚ) (20307663161236,20375636180496), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20502963420471,20572518903658)⟩,⟨powerIntervalFromScaled (158512501589498249/500000000000000000:ℚ) (1843997246440,1848694372157), powerIntervalFromScaled (358476336620859487/1000000000000000000:ℚ) (2209532265079,2214557775984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (23999674929117,24098986634749), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24212952648251,24314161592942)⟩,⟨powerIntervalFromScaled (343113089983548249/500000000000000000:ℚ) (5745518249344,5750311334823), powerIntervalFromScaled (732640605549259487/1000000000000000000:ℚ) (6326453463153,6330813543383)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21456676113194,21534084823056), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21629207665366,21708058867559)⟩,⟨powerIntervalFromScaled (418630195936998739/1000000000000000000:ℚ) (2776187122220,2781545757570), powerIntervalFromScaled (458871131977338213/1000000000000000000:ℚ) (3177685377196,3183171931271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20502963420471,20572518903658), powerIntervalFromScaled (144872381951/102789888000:ℚ) (20699251469409,20770406333951)⟩,⟨powerIntervalFromScaled (323258926664698739/1000000000000000000:ℚ) (1897607706155,1902359352472), powerIntervalFromScaled (365105878616538213/1000000000000000000:ℚ) (2269930766596,2275001328359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24212952648251,24314161592942), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24427227500315,24530351557495)⟩,⟨powerIntervalFromScaled (694257849442698739/1000000000000000000:ℚ) (5844756982196,5849482119668), powerIntervalFromScaled (741100400970938213/1000000000000000000:ℚ) (6434255425304,6438526100258)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5299001517864,5314824245869), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21629207665366,21708058867559), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101)⟩,⟨powerIntervalFromScaled (105607391427976279/250000000000000000:ℚ) (2813347114679,2818721079425), powerIntervalFromScaled (57878059205261823/125000000000000000:ℚ) (3220104451854,3225599881435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (20699251469409,20770406333951), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570)⟩,⟨powerIntervalFromScaled (82358486529051279/250000000000000000:ℚ) (1951194613245,1955998476056), powerIntervalFromScaled (46459600461124323/125000000000000000:ℚ) (2330307940663,2335421118336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24427227500315,24530351557495), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24642499982721,24747557076943)⟩,⟨powerIntervalFromScaled (175557887301701279/250000000000000000:ℚ) (5943816617711,5948471402791), powerIntervalFromScaled (93687825690786823/125000000000000000:ℚ) (6541899630230,6546078321019)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21802469371208,21882775758101), powerIntervalFromScaled (298044575791/205579776000:ℚ) (21976461560546,22058235858212)⟩,⟨powerIntervalFromScaled (426144069584047203/1000000000000000000:ℚ) (2849829809457,2855218105326), powerIntervalFromScaled (233546385410044931/500000000000000000:ℚ) (3261829329053,3267332668322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20896527840934,20969299058570), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21094793065836,21169197662423)⟩,⟨powerIntervalFromScaled (335549916556647203/1000000000000000000:ℚ) (2004738221827,2009592044686), powerIntervalFromScaled (189094475620594931/500000000000000000:ℚ) (2390643908907,2395797319969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24642499982721,24747557076943), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24858770591071,24965778697842)⟩,⟨powerIntervalFromScaled (710147130735347203/1000000000000000000:ℚ) (6042680437898,6047262534421), powerIntervalFromScaled (378923527391544931/500000000000000000:ℚ) (6649368773910,6653452973506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5539448876626,5554832157213), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (21976461560546,22058235858212), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239)⟩,⟨powerIntervalFromScaled (429773544080135179/1000000000000000000:ℚ) (2885622567245,2891024239910), powerIntervalFromScaled (235537921327831303/500000000000000000:ℚ) (3302846548727,3308356880488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21094793065836,21169197662423), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21294047672821,21370102728149)⟩,⟨powerIntervalFromScaled (341606694609135179/1000000000000000000:ℚ) (2058219286849,2063120861021), powerIntervalFromScaled (192321081223331303/500000000000000000:ℚ) (2450919258487,2456110572810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24858770591071,24965778697842), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25076039819166,25185016964792)⟩,⟨powerIntervalFromScaled (718004447132635179/1000000000000000000:ℚ) (6141331983741,6145839123346), powerIntervalFromScaled (383066793055481303/500000000000000000:ℚ) (6756645807712,6760633080531)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22151184562120,22234439530239), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22326638703589,22411387135348)⟩,⟨powerIntervalFromScaled (433317827392361131/1000000000000000000:ℚ) (2920713077164,2926127215339), powerIntervalFromScaled (474973510133623367/1000000000000000000:ℚ) (3343142973223,3348659427993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21294047672821,21370102728149), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21494292188532,21572014836142)⟩,⟨powerIntervalFromScaled (347604138462461131/1000000000000000000:ℚ) (2111619041960,2116566206431), powerIntervalFromScaled (391036280213023367/1000000000000000000:ℚ) (2511115022865,2516341962639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25076039819166,25185016964792), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25294308159024,25405272420445)⟩,⟨powerIntervalFromScaled (725803353096961131/1000000000000000000:ℚ) (6239755048679,6244185030373), powerIntervalFromScaled (774362038643323367/1000000000000000000:ℚ) (6863713932121,6867601913606)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22326638703589,22411387135348), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536)⟩,⟨powerIntervalFromScaled (436776759345406661/1000000000000000000:ℚ) (2955089351121,2960515085651), powerIntervalFromScaled (478785596042902611/1000000000000000000:ℚ) (3382705781889,3388227536987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21494292188532,21572014836142), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562)⟩,⟨powerIntervalFromScaled (353542107839706661/1000000000000000000:ℚ) (2164919179016,2169909820456), powerIntervalFromScaled (397371149145502611/1000000000000000000:ℚ) (2571212663883,2576473003509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25294308159024,25405272420445), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25513576100894,25626545605522)⟩,⟨powerIntervalFromScaled (733543704888906661/1000000000000000000:ℚ) (6337933672399,6342284362127), powerIntervalFromScaled (782532253241502611/1000000000000000000:ℚ) (6970556590766,6974342986964)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22502824311536,22589079033536), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22679741711482,22767515583641)⟩,⟨powerIntervalFromScaled (17193366459523/39062500000000:ℚ) (2988739718480,2994176221420), powerIntervalFromScaled (482511924941013563/1000000000000000000:ℚ) (3421522465948,3427048744569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21695527137565,21774934564562), powerIntervalFromScaled (148770293573/102789888000:ℚ) (21897753042486,21978862489359)⟩,⟨powerIntervalFromScaled (449275579958361/1250000000000000:ℚ) (2218101829011,2223133881699), powerIntervalFromScaled (403646615512813563/1000000000000000000:ℚ) (2631194055054,2636485620998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25513576100894,25626545605522), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25733844133265,25848837058830)⟩,⟨powerIntervalFromScaled (463265850187243/625000000000000:ℚ) (6435852134901,6440121465106), powerIntervalFromScaled (790644072459913563/1000000000000000000:ℚ) (7077157464717,7080840051846)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800), powerIntervalFromScaled (203/256:ℚ) (6101202431132,6115371908041)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22679741711482,22767515583641), powerIntervalFromScaled (606127698149/411159552000:ℚ) (22768474934889,22857013214983)⟩,⟨powerIntervalFromScaled (450659796450324471/1000000000000000000:ℚ) (3094353712170,3099820337908), powerIntervalFromScaled (477183930282742741/1000000000000000000:ℚ) (3366065112683,3371584723713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (21897753042486,21978862489359), powerIntervalFromScaled (5846867433/4030976000:ℚ) (21999237766156,22081204704784)⟩,⟨powerIntervalFromScaled (372460929550724471/1000000000000000000:ℚ) (2337546769810,2342664897494), powerIntervalFromScaled (399603079262842741/1000000000000000000:ℚ) (2592494806788,2597766464516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25733844133265,25848837058830), powerIntervalFromScaled (321730694891/205579776000:ℚ) (25844353335566,25960364803927)⟩,⟨powerIntervalFromScaled (756070038628624471/1000000000000000000:ℚ) (6626435364700,6630539948886), powerIntervalFromScaled (787519089177142741/1000000000000000000:ℚ) (7036029335254,7039752261393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6101202431132,6115371908041), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (606127698149/411159552000:ℚ) (22768474934889,22857013214983), powerIntervalFromScaled (151810773053/102789888000:ℚ) (22857391227886,22946697143345)⟩,⟨powerIntervalFromScaled (9046225175643183/20000000000000000:ℚ) (3111056289571,3116527177424), powerIntervalFromScaled (119738304344543873/250000000000000000:ℚ) (3384448820608,3389970793149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4030976000:ℚ) (21999237766156,22081204704784), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22100970423850,22183799184292)⟩,⟨powerIntervalFromScaled (7507750838177183/20000000000000000:ℚ) (2364627881985,2369764229595), powerIntervalFromScaled (100665855368218873/250000000000000000:ℚ) (2621767351205,2627054147160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (25844353335566,25960364803927), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25955112742886,26072147317274)⟩,⟨powerIntervalFromScaled (15197981976997183/20000000000000000:ℚ) (6675883148942,6679943632780), powerIntervalFromScaled (197874558692768873/250000000000000000:ℚ) (7088412519126,7092084004445)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (205/256:ℚ) (6229950527877,6243806837467)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (22857391227886,22946697143345), powerIntervalFromScaled (24334339451/16446382080:ℚ) (22946490630866,23036567413259)⟩,⟨powerIntervalFromScaled (453941269534283877/1000000000000000000:ℚ) (3127570142251,3133045111368), powerIntervalFromScaled (24035047648768409/50000000000000000:ℚ) (3402640076700,3408164238100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22100970423850,22183799184292), powerIntervalFromScaled (299489542957/205579776000:ℚ) (22202951080324,22286645999261)⟩,⟨powerIntervalFromScaled (378299189130683877/1000000000000000000:ℚ) (2391669526666,2396823601648), powerIntervalFromScaled (20285440578778409/50000000000000000:ℚ) (2651001240220,2656302663319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25955112742886,26072147317274), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26066122415800,26184184665688)⟩,⟨powerIntervalFromScaled (763713421034283877/1000000000000000000:ℚ) (6725257600536,6729273500013), powerIntervalFromScaled (39773133910913409/50000000000000000:ℚ) (7140725838650,7144345370982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6229950527877,6243806837467), powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439)⟩ ![
    ⟨⟨powerIntervalFromScaled (24334339451/16446382080:ℚ) (22946490630866,23036567413259), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23035773184158,23126624069184)⟩,⟨powerIntervalFromScaled (455549809408792409/1000000000000000000:ℚ) (3143893914636,3149372789055), powerIntervalFromScaled (482427115840238587/1000000000000000000:ℚ) (3420637442999,3426163625896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (299489542957/205579776000:ℚ) (22202951080324,22286645999261), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22305179800212,22389745220939)⟩,⟨powerIntervalFromScaled (381195854354592409/1000000000000000000:ℚ) (2418669624428,2423840940218), powerIntervalFromScaled (408739231015738587/1000000000000000000:ℚ) (2680194350783,2685509896289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26066122415800,26184184665688), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26177382414774,26296476915871)⟩,⟨powerIntervalFromScaled (767512987902192409/1000000000000000000:ℚ) (6774556834830,6778527674141), powerIntervalFromScaled (799412400508938587/1000000000000000000:ℚ) (7192967345005,7196534420726)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439), powerIntervalFromScaled (207/256:ℚ) (6360125856459,6373652858627)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23035773184158,23126624069184), powerIntervalFromScaled (610589274401/411159552000:ℚ) (23125238928025,23216867155511)⟩,⟨powerIntervalFromScaled (457136859201291837/1000000000000000000:ℚ) (3160026269783,3165508878374), powerIntervalFromScaled (484131684841515963/1000000000000000000:ℚ) (3438439500094,3443967542354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22305179800212,22389745220939), powerIntervalFromScaled (300788846831/205579776000:ℚ) (22407656648025,22493096920434)⟩,⟨powerIntervalFromScaled (384077520806691837/1000000000000000000:ℚ) (2445626119149,2450814195162), powerIntervalFromScaled (411754661333815963/1000000000000000000:ℚ) (2709344582508,2714673752017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26177382414774,26296476915871), powerIntervalFromScaled (324329302639/205579776000:ℚ) (26288892800165,26409024134408)⟩,⟨powerIntervalFromScaled (771297782262891837/1000000000000000000:ℚ) (6823778980886,6827704292405), powerIntervalFromScaled (803347382731215963/1000000000000000000:ℚ) (7245135103052,7248649227053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6360125856459,6373652858627), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (610589274401/411159552000:ℚ) (23125238928025,23216867155511), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559)⟩,⟨powerIntervalFromScaled (114675599950006493/250000000000000000:ℚ) (3175965889254,3181452065657), powerIntervalFromScaled (485814638948875029/1000000000000000000:ℚ) (3456044846992,3461574591653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300788846831/205579776000:ℚ) (22407656648025,22493096920434), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725)⟩,⟨powerIntervalFromScaled (96736042950006493/250000000000000000:ℚ) (2472536977589,2477741339202), powerIntervalFromScaled (414755084165475029/1000000000000000000:ℚ) (2738449857282,2743792158706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (26288892800165,26409024134408), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26400653632227,26521826387767)⟩,⟨powerIntervalFromScaled (193766946753506493/250000000000000000:ℚ) (6872922181332,6876801505581), powerIntervalFromScaled (807267606069675029/1000000000000000000:ℚ) (7297227191182,7300687876840)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (209/256:ℚ) (6491730219412,6504911616505)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23214887902665,23307296716559), powerIntervalFromScaled (612820062527/411159552000:ℚ) (23304720148212,23397912796575)⟩,⟨powerIntervalFromScaled (92049282436969531/200000000000000000:ℚ) (3191711472994,3197201055560), powerIntervalFromScaled (487475957232259363/1000000000000000000:ℚ) (3473452100996,3478983396206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22510381688150,22596701168725), powerIntervalFromScaled (20139210047/13705318400:ℚ) (22613354984853,22700558036653)⟩,⟨powerIntervalFromScaled (77959158146669531/200000000000000000:ℚ) (2499400188977,2504620367515), powerIntervalFromScaled (417740481240059363/1000000000000000000:ℚ) (2767508118873,2772863066427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26400653632227,26521826387767), powerIntervalFromScaled (325628606513/205579776000:ℚ) (26512664971106,26634883742301)⟩,⟨powerIntervalFromScaled (155764597028209531/200000000000000000:ℚ) (6921984592217,6925817477840), powerIntervalFromScaled (811173051804859363/1000000000000000000:ℚ) (7349241701176,7352648470325)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6491730219412,6504911616505), powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957)⟩ ![
    ⟨⟨powerIntervalFromScaled (612820062527/411159552000:ℚ) (23304720148212,23397912796575), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23394735704735,23488715439737)⟩,⟨powerIntervalFromScaled (461768877426191067/1000000000000000000:ℚ) (3207261739206,3212754570936), powerIntervalFromScaled (122278904715207043/250000000000000000:ℚ) (3490659897591,3496192596548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/13705318400:ℚ) (22613354984853,22700558036653), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22716576602276,22804667594931)⟩,⟨powerIntervalFromScaled (392632361090291067/1000000000000000000:ℚ) (2526213764611,2531449297333), powerIntervalFromScaled (105177708595057043/250000000000000000:ℚ) (2796517332558,2801884446742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (26512664971106,26634883742301), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26624926876842,26748196264248)⟩,⟨powerIntervalFromScaled (782563359715591067/1000000000000000000:ℚ) (6970964382860,6974750386592), powerIntervalFromScaled (203765925327982043/250000000000000000:ℚ) (7401176738056,7404529120962)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957), powerIntervalFromScaled (211/256:ℚ) (6624765404186,6637584742159)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23394735704735,23488715439737), powerIntervalFromScaled (615050850653/411159552000:ℚ) (23484934612239,23579704690156)⟩,⟨powerIntervalFromScaled (463269776684971729/1000000000000000000:ℚ) (3222615424245,3228111352730), powerIntervalFromScaled (245366801551239839/500000000000000000:ℚ) (3507666890331,3513200851221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22716576602276,22804667594931), powerIntervalFromScaled (303387454579/205579776000:ℚ) (22820046604443,22909029914137)⟩,⟨powerIntervalFromScaled (395453866439071729/1000000000000000000:ℚ) (2552975737483,2558226167567), powerIntervalFromScaled (211833062750289839/500000000000000000:ℚ) (2825475484764,2830854292346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26624926876842,26748196264248), powerIntervalFromScaled (108975970129/68526592000:ℚ) (26737439409371,26861764019730)⟩,⟨powerIntervalFromScaled (786288893895671729/1000000000000000000:ℚ) (7019859735722,7023598422359), powerIntervalFromScaled (409469768029939839/500000000000000000:ℚ) (7453030419955,7456327955284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6624765404186,6637584742159), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (615050850653/411159552000:ℚ) (23484934612239,23579704690156), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23575316910667,23670880591868)⟩,⟨powerIntervalFromScaled (23237454560532833/50000000000000000:ℚ) (3237771282491,3243270159852), powerIntervalFromScaled (246164944661074483/500000000000000000:ℚ) (3524471750720,3530006836654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (303387454579/205579776000:ℚ) (22820046604443,22909029914137), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22923765055255,23013645064718)⟩,⟨powerIntervalFromScaled (19913014521552833/50000000000000000:ℚ) (2579684161900,2584949038422), powerIntervalFromScaled (213303168303574483/500000000000000000:ℚ) (2854380582713,2859770616713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (26737439409371,26861764019730), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26850202628523,26975587074756)⟩,⟨powerIntervalFromScaled (39499978546192833/50000000000000000:ℚ) (7068668846251,7072359788624), powerIntervalFromScaled (411400268805474483/500000000000000000:ℚ) (7504800877977,7508043112769)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (213/256:ℚ) (6759233183407,6771673852966)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23575316910667,23670880591868), powerIntervalFromScaled (617281638779/411159552000:ℚ) (23665882639895,23762243188844)⟩,⟨powerIntervalFromScaled (233103401170788573/500000000000000000:ℚ) (3252728086255,3258229769080), powerIntervalFromScaled (493904456981793063/1000000000000000000:ℚ) (3541073168111,3546609247070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22923765055255,23013645064718), powerIntervalFromScaled (304686758453/205579776000:ℚ) (23027732018492,23118513116989)⟩,⟨powerIntervalFromScaled (200525808400188573/500000000000000000:ℚ) (2606337113126,2611615991047), powerIntervalFromScaled (429531449796293063/1000000000000000000:ℚ) (2883230654084,2888631453752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26850202628523,26975587074756), powerIntervalFromScaled (328227214261/205579776000:ℚ) (26963216594024,27089665495220)⟩,⟨powerIntervalFromScaled (396847687063588573/500000000000000000:ℚ) (7117389922763,7121032701704), powerIntervalFromScaled (826646687619393063/1000000000000000000:ℚ) (7556486256066,7559672745704)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6759233183407,6771673852966), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (617281638779/411159552000:ℚ) (23665882639895,23762243188844), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23756631839739,23853792524983)⟩,⟨powerIntervalFromScaled (467642891502962743/1000000000000000000:ℚ) (3267484625657,3272988974942), powerIntervalFromScaled (495457285638676017/1000000000000000000:ℚ) (3557469849595,3563006794365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304686758453/205579776000:ℚ) (23027732018492,23118513116989), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23131947557816,23223634141137)⟩,⟨powerIntervalFromScaled (403827829362662743/1000000000000000000:ℚ) (2632932687027,2638225127174), powerIntervalFromScaled (432441447254076017/1000000000000000000:ℚ) (2912023746682,2917434857483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (26963216594024,27089665495220), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27076481365495,27203999346902)⟩,⟨powerIntervalFromScaled (797376286915862743/1000000000000000000:ℚ) (7166021186295,7169615390613), powerIntervalFromScaled (830477967830576017/1000000000000000000:ℚ) (7608084710872,7611215019053)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (215/256:ℚ) (6895135315144,6907180552869)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23756631839739,23853792524983), powerIntervalFromScaled (7288381493/4837171200:ℚ) (23847564549948,23945528644116)⟩,⟨powerIntervalFromScaled (469057340207415739/1000000000000000000:ℚ) (3282039708541,3287546589625), powerIntervalFromScaled (496988354945092283/1000000000000000000:ℚ) (3573660519907,3579198208014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23131947557816,23223634141137), powerIntervalFromScaled (101995354109/68526592000:ℚ) (23236411736770,23329008207216)⟩,⟨powerIntervalFromScaled (406588912015115739/1000000000000000000:ℚ) (2659468999746,2664774568790), powerIntervalFromScaled (435336311255092283/1000000000000000000:ℚ) (2940757928116,2946178901710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27076481365495,27203999346902), powerIntervalFromScaled (65905303627/41115955200:ℚ) (27189997002455,27318588695470)⟩,⟨powerIntervalFromScaled (801042292783015739/1000000000000000000:ℚ) (7214560870490,7218106096937), powerIntervalFromScaled (834294360080492283/1000000000000000000:ℚ) (7659594411630,7662668110339)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6895135315144,6907180552869), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (7288381493/4837171200:ℚ) (23847564549948,23945528644116), powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007)⟩,⟨powerIntervalFromScaled (117612532513158097/250000000000000000:ℚ) (3296392160352,3301901442859), powerIntervalFromScaled (62312205580903283/125000000000000000:ℚ) (3589643921318,3595182234972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101995354109/68526592000:ℚ) (23236411736770,23329008207216), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151)⟩,⟨powerIntervalFromScaled (102333712183708097/250000000000000000:ℚ) (2685944187356,2691262457800), powerIntervalFromScaled (54777003020203283/125000000000000000:ℚ) (2969431285488,2974861679709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (27189997002455,27318588695470), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27303763564317,27433433606478)⟩,⟨powerIntervalFromScaled (201173343825833097/250000000000000000:ℚ) (7263007221458,7266503074700), powerIntervalFromScaled (104761980786790783/125000000000000000:ℚ) (7711013540027,7714030209505)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (217/256:ℚ) (7032473543164,7044106432611)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (23938680810212,24037451590007), powerIntervalFromScaled (621743215031/411159552000:ℚ) (24029980660154,24129561406349)⟩,⟨powerIntervalFromScaled (471821242722090141/1000000000000000000:ℚ) (3310540824063,3316052381839), powerIntervalFromScaled (99997026916860247/200000000000000000:ℚ) (3605418813544,3610957639575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23341124618776,23434635385151), powerIntervalFromScaled (307285366201/205579776000:ℚ) (23446086267139,23540515744741)⟩,⟨powerIntervalFromScaled (412065623578490141/1000000000000000000:ℚ) (2712356405556,2717686955708), powerIntervalFromScaled (88216113684700247/200000000000000000:ℚ) (2998041925097,3003481303933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27303763564317,27433433606478), powerIntervalFromScaled (110275274003/68526592000:ℚ) (27417781110394,27548534145370)⟩,⟨powerIntervalFromScaled (808329518132590141/1000000000000000000:ℚ) (7311358497656,7314804590245), powerIntervalFromScaled (168376481697280247/200000000000000000:ℚ) (7762340290090,7765299518807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (7032473543164,7044106432611), powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476)⟩ ![
    ⟨⟨powerIntervalFromScaled (621743215031/411159552000:ℚ) (24029980660154,24129561406349), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24121464139338,24221858136767)⟩,⟨powerIntervalFromScaled (118292664995779989/250000000000000000:ℚ) (3324484560062,3329998271113), powerIntervalFromScaled (125362701171909721/250000000000000000:ℚ) (3620983973652,3626523203445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (307285366201/205579776000:ℚ) (23446086267139,23540515744741), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23551296745046,23646649355652)⟩,⟨powerIntervalFromScaled (103695305170404989/250000000000000000:ℚ) (2738703829353,2744046243309), powerIntervalFromScaled (110982481644034721/250000000000000000:ℚ) (3026587972133,3032035905707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110275274003/68526592000:ℚ) (27417781110394,27548534145370), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27532049699895,27663890377474)⟩,⟨powerIntervalFromScaled (202987676251779989/250000000000000000:ℚ) (7359612969769,7363008922112), powerIntervalFromScaled (211413507189584721/250000000000000000:ℚ) (7813572868055,7816474252676)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476), powerIntervalFromScaled (219/256:ℚ) (7171249597173,7182453069966)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24121464139338,24221858136767), powerIntervalFromScaled (623974003157/411159552000:ℚ) (24213131287264,24314341824819)⟩,⟨powerIntervalFromScaled (237249181843402073/500000000000000000:ℚ) (3338222246072,3343737992501), powerIntervalFromScaled (100578926996084201/200000000000000000:ℚ) (3636338195972,3641877725407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23551296745046,23646649355652), powerIntervalFromScaled (12343386803/8223191040:ℚ) (23656756115567,23753036287425)⟩,⟨powerIntervalFromScaled (208740812128802073/500000000000000000:ℚ) (2764984652765,2770338520390), powerIntervalFromScaled (89352816248204201/200000000000000000:ℚ) (3055067570410,3060523634954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27532049699895,27663890377474), powerIntervalFromScaled (332125125883/205579776000:ℚ) (27646569391925,27779502368011)⟩,⟨powerIntervalFromScaled (407778459871252073/500000000000000000:ℚ) (7407768920585,7411114360913), powerIntervalFromScaled (169882137859924201/200000000000000000:ℚ) (7864709492262,7867552637625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7171249597173,7182453069966), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (623974003157/411159552000:ℚ) (24213131287264,24314341824819), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24304982143369,24407012513996)⟩,⟨powerIntervalFromScaled (59475541970892259/125000000000000000:ℚ) (3351752777059,3357270445004), powerIntervalFromScaled (504316605575997963/1000000000000000000:ℚ) (3651480292002,3657020021392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8223191040:ℚ) (23656756115567,23753036287425), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472)⟩,⟨powerIntervalFromScaled (52520852324679759/125000000000000000:ℚ) (2791197088529,2796562005434), powerIntervalFromScaled (449583015123597963/1000000000000000000:ℚ) (3083478882069,3088942659907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332125125883/205579776000:ℚ) (27646569391925,27779502368011), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27761340245490,27895370182088)⟩,⟨powerIntervalFromScaled (102393518279154759/125000000000000000:ℚ) (7455824644881,7459119209222), powerIntervalFromScaled (853152372385197963/1000000000000000000:ℚ) (7915748393024,7918532912105)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (221/256:ℚ) (7311465193068,7322222029962)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24304982143369,24407012513996), powerIntervalFromScaled (626204791283/411159552000:ℚ) (24397016747029,24499870247718)⟩,⟨powerIntervalFromScaled (238544279120057611/500000000000000000:ℚ) (3365075065148,3370594544718), powerIntervalFromScaled (20228667867095037/40000000000000000:ℚ) (3666409090328,3671948924354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23762464441653,23859676609472), powerIntervalFromScaled (103294657983/68526592000:ℚ) (23868421786141,23966570391080)⟩,⟨powerIntervalFromScaled (211418394034257611/500000000000000000:ℚ) (2817339367819,2822714935338), powerIntervalFromScaled (18095468440543037/40000000000000000:ℚ) (3111820087326,3117291166850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27761340245490,27895370182088), powerIntervalFromScaled (333424429757/205579776000:ℚ) (27876362319494,28011493884702)⟩,⟨powerIntervalFromScaled (411362184226107611/500000000000000000:ℚ) (7503778449313,7507021781458), powerIntervalFromScaled (34275162415031037/40000000000000000:ℚ) (7966687812529,7969413326413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7311465193068,7322222029962), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (626204791283/411159552000:ℚ) (24397016747029,24499870247718), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24489235137559,24592915069342)⟩,⟨powerIntervalFromScaled (478351013202799521/1000000000000000000:ℚ) (3378188039532,3383709224750), powerIntervalFromScaled (126773722144278677/250000000000000000:ℚ) (3681123436546,3686663284195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103294657983/68526592000:ℚ) (23868421786141,23966570391080), powerIntervalFromScaled (155266812943/102789888000:ℚ) (23974628211751,24073717701406)⟩,⟨powerIntervalFromScaled (425491517113999521/1000000000000000000:ℚ) (2843409739967,2848795565139), powerIntervalFromScaled (113793787945878677/250000000000000000:ℚ) (3140089384200,3145567359848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333424429757/205579776000:ℚ) (27876362319494,28011493884702), powerIntervalFromScaled (167037040847/102789888000:ℚ) (27991635672739,28127873540740)⟩,⟨powerIntervalFromScaled (826285570449299521/1000000000000000000:ℚ) (7551628652291,7554820403767), powerIntervalFromScaled (215147683929228677/250000000000000000:ℚ) (8017526004723,8020192142575)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (223/256:ℚ) (7453122033163,7463414865101)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24489235137559,24592915069342), powerIntervalFromScaled (628435579409/411159552000:ℚ) (24581637354211,24686147022155)⟩,⟨powerIntervalFromScaled (479591682833325331/1000000000000000000:ℚ) (3391090646408,3396613435139), powerIntervalFromScaled (12711279041384683/25000000000000000:ℚ) (3695622193172,3701161967673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (23974628211751,24073717701406), powerIntervalFromScaled (311183277823/205579776000:ℚ) (24081083781086,24181118609484)⟩,⟨powerIntervalFromScaled (428130990252525331/1000000000000000000:ℚ) (2869406472201,2874802167743), powerIntervalFromScaled (11448708009707183/25000000000000000:ℚ) (3168284988264,3173769460496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (27991635672739,28127873540740), powerIntervalFromScaled (111574577877/68526592000:ℚ) (28107160363925,28244509214978)⟩,⟨powerIntervalFromScaled (829831736351325331/1000000000000000000:ℚ) (7599373583881,7602513413920), powerIntervalFromScaled (21607184523442183/25000000000000000:ℚ) (8068261235196,8070867634234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7453122033163,7463414865101), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (628435579409/411159552000:ℚ) (24581637354211,24686147022155), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377)⟩,⟨powerIntervalFromScaled (480810549389344223/1000000000000000000:ℚ) (3403781848884,3409306142778), powerIntervalFromScaled (509785496379941653/1000000000000000000:ℚ) (3709904239570,3715443858332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311183277823/205579776000:ℚ) (24081083781086,24181118609484), powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221)⟩,⟨powerIntervalFromScaled (430755192076844223/1000000000000000000:ℚ) (2895327849380,2900733033667), powerIntervalFromScaled (460706199864341653/1000000000000000000:ℚ) (3196405132397,3201895707673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111574577877/68526592000:ℚ) (28107160363925,28244509214978), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28222936451655,28361400972085)⟩,⟨powerIntervalFromScaled (833362850360744223/1000000000000000000:ℚ) (7647011585689,7650099161194), powerIntervalFromScaled (867968978650741653/1000000000000000000:ℚ) (8118891781090,8121438086550)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (225/256:ℚ) (7596221806421,7606033115568)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24674223436176,24779566149377), powerIntervalFromScaled (126133273507/82231910400:ℚ) (24766993422585,24873172494164)⟩,⟨powerIntervalFromScaled (30125474700507013/62500000000000000:ℚ) (3416260626913,3421786331340), powerIntervalFromScaled (255548936652692781/500000000000000000:ℚ) (3723968471881,3729507856427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24187788556636,24288773184221), powerIntervalFromScaled (312482581697/205579776000:ℚ) (24294742600775,24396681494401)⟩,⟨powerIntervalFromScaled (27085256703382013/62500000000000000:ℚ) (2921172173751,2926586470792), powerIntervalFromScaled (231724386664542781/500000000000000000:ℚ) (3224448066544,3229944357299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28222936451655,28361400972085), powerIntervalFromScaled (67204607501/41115955200:ℚ) (28338963994429,28478548876618)⟩,⟨powerIntervalFromScaled (52304931047250763/62500000000000000:ℚ) (7694541010764,7697576006284), powerIntervalFromScaled (435817755775392781/500000000000000000:ℚ) (8169415930979,8171901796089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7596221806421,7606033115568), powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541)⟩ ![
    ⟨⟨powerIntervalFromScaled (126133273507/82231910400:ℚ) (24766993422585,24873172494164), powerIntervalFromScaled (315890880799/205579776000:ℚ) (24859947352505,24966966099602)⟩,⟨powerIntervalFromScaled (483182802705010971/1000000000000000000:ℚ) (3428525977216,3434053001202), powerIntervalFromScaled (512388273071910251/1000000000000000000:ℚ) (3737813802942,3743352878847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312482581697/205579776000:ℚ) (24294742600775,24396681494401), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24401945975764,24504843608679)⟩,⟨powerIntervalFromScaled (435957720524010971/1000000000000000000:ℚ) (2946937764688,2952360804103), powerIntervalFromScaled (466176023979610251/1000000000000000000:ℚ) (3252412057480,3257913682100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67204607501/41115955200:ℚ) (28338963994429,28478548876618), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28455243050649,28595952993027)⟩,⟨powerIntervalFromScaled (840379859889410971/1000000000000000000:ℚ) (7741960223482,7744942321177), powerIntervalFromScaled (875286962414410251/1000000000000000000:ℚ) (8219831984779,8222257070726)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541), powerIntervalFromScaled (227/256:ℚ) (7740766188679,7750078309440)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (24859947352505,24966966099602), powerIntervalFromScaled (632897155661/411159552000:ℚ) (24953085264947,25060947008712)⟩,⟨powerIntervalFromScaled (3027100964832879/6250000000000000:ℚ) (3440576913212,3446105169377), powerIntervalFromScaled (64207084550596919/125000000000000000:ℚ) (3751439162220,3756977859046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24401945975764,24504843608679), powerIntervalFromScaled (104593961857/68526592000:ℚ) (24509398743748,24613259595592)⟩,⟨powerIntervalFromScaled (1370425052184877/3125000000000000:ℚ) (2972622958472,2978054375466), powerIntervalFromScaled (58610991886596919/125000000000000000:ℚ) (3280295388586,3285801971384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28455243050649,28595952993027), powerIntervalFromScaled (337322341379/205579776000:ℚ) (28571773678617,28713613385654)⟩,⟨powerIntervalFromScaled (5274160776172879/6250000000000000:ℚ) (7789267599452,7792196489068), powerIntervalFromScaled (109865414262371919/125000000000000000:ℚ) (8270138253637,8272502229541)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7740766188679,7750078309440), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (632897155661/411159552000:ℚ) (24953085264947,25060947008712), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25046407198856,25155115264452)⟩,⟨powerIntervalFromScaled (15170863524487253/31250000000000000:ℚ) (3452412464957,3457941869447), powerIntervalFromScaled (514903064114057849/1000000000000000000:ℚ) (3764843495750,3770381746982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104593961857/68526592000:ℚ) (24509398743748,24613259595592), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548)⟩,⟨powerIntervalFromScaled (6892171572870189/15625000000000000:ℚ) (2998226108043,3003665543383), powerIntervalFromScaled (471584490023657849/1000000000000000000:ℚ) (3308096359622,3313607530815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337322341379/205579776000:ℚ) (28571773678617,28713613385654), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28688555936536,28831530118730)⟩,⟨powerIntervalFromScaled (26479264817206003/31250000000000000:ℚ) (7836461525417,7839336904247), powerIntervalFromScaled (882544549541857849/1000000000000000000:ℚ) (8320333059839,8322635602718)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (229/256:ℚ) (7886756842862,7895551962888)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25046407198856,25155115264452), powerIntervalFromScaled (635127943787/411159552000:ℚ) (25139913193121,25249470909709)⟩,⟨powerIntervalFromScaled (60822152572835391/125000000000000000:ℚ) (3464031679067,3469562151496), powerIntervalFromScaled (103225483418612539/200000000000000000:ℚ) (3778025766057,3783563509039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24617100966761,24721929523548), powerIntervalFromScaled (63016237889/41115955200:ℚ) (24725052706723,24830853460834)⟩,⟨powerIntervalFromScaled (55455824671647891/125000000000000000:ℚ) (3023745582785,3029192682776), powerIntervalFromScaled (94853134441112539/200000000000000000:ℚ) (3335813286521,3341328682199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28688555936536,28831530118730), powerIntervalFromScaled (6639640103/4030976000:ℚ) (28805589882512,28949703256384)⟩,⟨powerIntervalFromScaled (106349011793835391/125000000000000000:ℚ) (7883540399149,7886361972009), powerIntervalFromScaled (177230130352112539/200000000000000000:ℚ) (8370414736719,8372655531461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7886756842862,7895551962888), powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549)⟩ ![
    ⟨⟨powerIntervalFromScaled (635127943787/411159552000:ℚ) (25139913193121,25249470909709), powerIntervalFromScaled (12724866757/8223191040:ℚ) (25233603286570,25344013987308)⟩,⟨powerIntervalFromScaled (487664900493481819/1000000000000000000:ℚ) (3475433618667,3480965082047), powerIntervalFromScaled (258664858159047561/500000000000000000:ℚ) (3790984952102,3796522127971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63016237889/41115955200:ℚ) (24725052706723,24830853460834), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24833254025441,24940031475616)⟩,⟨powerIntervalFromScaled (446178851853681819/1000000000000000000:ℚ) (3049179768302,3054634184760), powerIntervalFromScaled (238465732574447561/500000000000000000:ℚ) (3363444501169,3368963763278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6639640103/4030976000:ℚ) (28805589882512,28949703256384), powerIntervalFromScaled (33927129719/20557977600:ℚ) (28922875574551,29068132862632)⟩,⟨powerIntervalFromScaled (854232569432581819/1000000000000000000:ℚ) (7930502629363,7933270108559), powerIntervalFromScaled (444870801925247561/500000000000000000:ℚ) (8420381628545,8422560367879)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549), powerIntervalFromScaled (231/256:ℚ) (8034195419197,8042455580371)⟩ ![
    ⟨⟨powerIntervalFromScaled (12724866757/8223191040:ℚ) (25233603286570,25344013987308), powerIntervalFromScaled (637358731913/411159552000:ℚ) (25327477517968,25438744540008)⟩,⟨powerIntervalFromScaled (488730655314142701/1000000000000000000:ℚ) (3486617363327,3492149744005), powerIntervalFromScaled (16203435713998371/31250000000000000:ℚ) (3803720049221,3809256602843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24833254025441,24940031475616), powerIntervalFromScaled (316380493319/205579776000:ℚ) (24941704984611,25049463635935)⟩,⟨powerIntervalFromScaled (448695729201242701/1000000000000000000:ℚ) (3074527066205,3079988456433), powerIntervalFromScaled (7493466444385123/15625000000000000:ℚ) (3390988351208,3396511127517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (28922875574551,29068132862632), powerIntervalFromScaled (339920949127/205579776000:ℚ) (29040413070561,29186819001387)⟩,⟨powerIntervalFromScaled (857657884112242701/1000000000000000000:ℚ) (7977346635613,7980059740911), powerIntervalFromScaled (13958084202903873/15625000000000000:ℚ) (8470232090451,8472348474913)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8034195419197,8042455580371), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (637358731913/411159552000:ℚ) (25327477517968,25438744540008), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25421535926024,25533662610502)⟩,⟨powerIntervalFromScaled (97954893583339813/200000000000000000:ℚ) (3497582008992,3503115236589), powerIntervalFromScaled (519668077822773507/1000000000000000000:ℚ) (3816230069060,3821765948967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (316380493319/205579776000:ℚ) (24941704984611,25049463635935), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712)⟩,⟨powerIntervalFromScaled (90239442916199813/200000000000000000:ℚ) (3099785893902,3105253920663), powerIntervalFromScaled (482216817743773507/1000000000000000000:ℚ) (3418443199836,3423969143913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (29040413070561,29186819001387), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29158202428354,29305761736455)⟩,⟨powerIntervalFromScaled (172213604635199813/200000000000000000:ℚ) (8024070848201,8026729306792), powerIntervalFromScaled (896877990418073507/1000000000000000000:ℚ) (8519964488326,8522018226234)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (233/256:ℚ) (8183083555420,8190790654831)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25421535926024,25533662610502), powerIntervalFromScaled (639589520039/411159552000:ℚ) (25515778549385,25628768241418)⟩,⟨powerIntervalFromScaled (490796321247762961/1000000000000000000:ℚ) (3508326667946,3513860675286), powerIntervalFromScaled (520804102463282257/1000000000000000000:ℚ) (3828514039522,3834049197843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25050405645816,25159150009712), powerIntervalFromScaled (105893265731/68526592000:ℚ) (25159356070530,25269090664747)⟩,⟨powerIntervalFromScaled (453683293226962961/1000000000000000000:ℚ) (3124954684400,3130429015892), powerIntervalFromScaled (484836344796182257/1000000000000000000:ℚ) (3445807425607,3451336196797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29158202428354,29305761736455), powerIntervalFromScaled (341220253001/205579776000:ℚ) (29276243705644,29424961131534)⟩,⟨powerIntervalFromScaled (864462971480762961/1000000000000000000:ℚ) (8070673708092,8073277254568), powerIntervalFromScaled (900423391474882257/1000000000000000000:ℚ) (8569577198731,8571568006148)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8183083555420,8190790654831), powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868)⟩ ![
    ⟨⟨powerIntervalFromScaled (639589520039/411159552000:ℚ) (25515778549385,25628768241418), powerIntervalFromScaled (320352457051/205579776000:ℚ) (25610205426640,25724061475320)⟩,⟨powerIntervalFromScaled (122949049581699377/250000000000000000:ℚ) (3518850468740,3524385191792), powerIntervalFromScaled (26095899903542101/50000000000000000:ℚ) (3840571004714,3846105397112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105893265731/68526592000:ℚ) (25159356070530,25269090664747), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25268556320115,25379285668718)⟩,⟨powerIntervalFromScaled (114038487610324377/250000000000000000:ℚ) (3150031886104,3155512195935), powerIntervalFromScaled (24372020870532101/50000000000000000:ℚ) (3473079422252,3478610685644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (29276243705644,29424961131534), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29394536960047,29544417250220)⟩,⟨powerIntervalFromScaled (216960678488174377/250000000000000000:ℚ) (8117153666819,8119702043136), powerIntervalFromScaled (45197678778042101/50000000000000000:ℚ) (8619068608819,8620996209526)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868), powerIntervalFromScaled (235/256:ℚ) (8333422876976,8340558667877)⟩ ![
    ⟨⟨powerIntervalFromScaled (320352457051/205579776000:ℚ) (25610205426640,25724061475320), powerIntervalFromScaled (128364061633/82231910400:ℚ) (25704816596319,25819542354709)⟩,⟨powerIntervalFromScaled (492774082246178587/1000000000000000000:ℚ) (3529152556152,3534687933960), powerIntervalFromScaled (130752436506499899/250000000000000000:ℚ) (3852400024892,3857933610497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25268556320115,25379285668718), powerIntervalFromScaled (318979101067/205579776000:ℚ) (25378006455822,25489735089183)⟩,⟨powerIntervalFromScaled (458609171593678587/1000000000000000000:ℚ) (3175015962630,3180501929788), powerIntervalFromScaled (122507254868349899/250000000000000000:ℚ) (3500257598488,3505791024891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29394536960047,29544417250220), powerIntervalFromScaled (913385485/548212736:ℚ) (29513082249086,29664130156000)⟩,⟨powerIntervalFromScaled (871207235586878587/1000000000000000000:ℚ) (8163509186397,8166002141847), powerIntervalFromScaled (226867131538774899/250000000000000000:ℚ) (8668437116231,8670301241697)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8333422876976,8340558667877), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (128364061633/82231910400:ℚ) (25704816596319,25819542354709), powerIntervalFromScaled (160733925557/102789888000:ℚ) (25799612096892,25915210922017)⟩,⟨powerIntervalFromScaled (493729956170192689/1000000000000000000:ℚ) (3539232091134,3544768065752), powerIntervalFromScaled (32754957986749591/62500000000000000:ℚ) (3864000176406,3869532917753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318979101067/205579776000:ℚ) (25378006455822,25489735089183), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580)⟩,⟨powerIntervalFromScaled (461048942120492689/1000000000000000000:ℚ) (3199905392610,3205396701439), powerIntervalFromScaled (30787633434018341/62500000000000000:ℚ) (3527340377841,3532875643759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (913385485/548212736:ℚ) (29513082249086,29664130156000), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29631879630184,29784099912257)⟩,⟨powerIntervalFromScaled (874556521446892689/1000000000000000000:ℚ) (8209738739243,8212176030419), powerIntervalFromScaled (56935514175749591/62500000000000000:ℚ) (8717681129028,8719481518377)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (237/256:ℚ) (8485214997215,8491761089968)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (25799612096892,25915210922017), powerIntervalFromScaled (644051096291/411159552000:ℚ) (25894591966771,26011067219617)⟩,⟨powerIntervalFromScaled (30916487708412413/62500000000000000:ℚ) (3549088250759,3554624767188), powerIntervalFromScaled (525126724894513283/1000000000000000000:ℚ) (3875370551663,3880902414620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25487706538792,25600438993580), powerIntervalFromScaled (18839906173/12092928000:ℚ) (25597656630059,25711397449230)⟩,⟨powerIntervalFromScaled (28967077970287413/62500000000000000:ℚ) (3224698669516,3230195009687), powerIntervalFromScaled (495159747855813283/1000000000000000000:ℚ) (3554326198475,3559862986075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29631879630184,29784099912257), powerIntervalFromScaled (343818860749/205579776000:ℚ) (29750929160671,29904326582273)⟩,⟨powerIntervalFromScaled (54868159791487413/62500000000000000:ℚ) (8255840808079,8258222198850), powerIntervalFromScaled (914452661160113283/1000000000000000000:ℚ) (8766799065603,8768535465585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8485214997215,8491761089968), powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919)⟩ ![
    ⟨⟨powerIntervalFromScaled (644051096291/411159552000:ℚ) (25894591966771,26011067219617), powerIntervalFromScaled (322583245177/205579776000:ℚ) (25989756244307,26107111289815)⟩,⟨powerIntervalFromScaled (495575607045925289/1000000000000000000:ℚ) (3558720228182,3564257234303), powerIntervalFromScaled (105230383792112333/200000000000000000:ℚ) (3886510259069,3892041212776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12092928000:ℚ) (25597656630059,25711397449230), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25707856790545,25822610523331)⟩,⟨powerIntervalFromScaled (465882073374725289/1000000000000000000:ℚ) (3249394301483,3254895367968), powerIntervalFromScaled (99540368462432333/200000000000000000:ℚ) (3581213513013,3586751510101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343818860749/205579776000:ℚ) (29750929160671,29904326582273), powerIntervalFromScaled (57411418781/34263296000:ℚ) (29870230897779,30024810229221)⟩,⟨powerIntervalFromScaled (881209326435925289/1000000000000000000:ℚ) (8301813885861,8304139147336), powerIntervalFromScaled (183584362580232333/200000000000000000:ℚ) (8815789354595,8817461519552)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919), powerIntervalFromScaled (239/256:ℚ) (8638461517588,8644399380591)⟩ ![
    ⟨⟨powerIntervalFromScaled (322583245177/205579776000:ℚ) (25989756244307,26107111289815), powerIntervalFromScaled (646281884417/411159552000:ℚ) (26085104967797,26203343174854)⟩,⟨powerIntervalFromScaled (496465350680833521/1000000000000000000:ℚ) (3568127232594,3573664679100), powerIntervalFromScaled (263577445838919587/500000000000000000:ℚ) (3897418422986,3902948439788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25707856790545,25822610523331), powerIntervalFromScaled (21438513921/13705318400:ℚ) (25818307081066,25934078282966)⟩,⟨powerIntervalFromScaled (468275405304633521/1000000000000000000:ℚ) (3273990811132,3279496304176), powerIntervalFromScaled (250114201244519587/500000000000000000:ℚ) (3608000788380,3613539688372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (29870230897779,30024810229221), powerIntervalFromScaled (345118164623/205579776000:ℚ) (29989784898648,30145550916172)⟩,⟨powerIntervalFromScaled (884512816028033521/1000000000000000000:ℚ) (8347656475690,8349925386187), powerIntervalFromScaled (460687832904819587/500000000000000000:ℚ) (8864650434808,8866258126648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8638461517588,8644399380591), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (646281884417/411159552000:ℚ) (26085104967797,26203343174854), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914)⟩,⟨powerIntervalFromScaled (248666508843013277/500000000000000000:ℚ) (3577308489180,3582846329516), powerIntervalFromScaled (132033906203629707/250000000000000000:ℚ) (3908094183697,3913623239075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21438513921/13705318400:ℚ) (25818307081066,25934078282966), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098)⟩,⟨powerIntervalFromScaled (235326614506463277/500000000000000000:ℚ) (3298486735405,3303996360499), powerIntervalFromScaled (125684853158229707/250000000000000000:ℚ) (3634686505637,3640226007529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345118164623/205579776000:ℚ) (29989784898648,30145550916172), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30109591220321,30266548706096)⟩,⟨powerIntervalFromScaled (443900505385563277/500000000000000000:ℚ) (8393367090741,8395579435757), powerIntervalFromScaled (231203550933179707/250000000000000000:ℚ) (8913380755145,8914923743306)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26180638175477,26299762916914), powerIntervalFromScaled (324814033303/205579776000:ℚ) (26372258196061,26493166140500)⟩,⟨powerIntervalFromScaled (244715141466454629/500000000000000000:ℚ) (3493965326186,3499498280152), powerIntervalFromScaled (538773658453143939/1000000000000000000:ℚ) (4024493573576,4030009324385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25929007562326,26045800795098), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26151159339354,26270010344121)⟩,⟨powerIntervalFromScaled (232133610808904629/500000000000000000:ℚ) (3232831934333,3238329862399), powerIntervalFromScaled (516458078815243939/1000000000000000000:ℚ) (3781588441426,3787126035156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30109591220321,30266548706096), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30349961053782,30509315846215)⟩,⟨powerIntervalFromScaled (441162793708654629/500000000000000000:ℚ) (8317295209384,8319601483229), powerIntervalFromScaled (940388629024643939/1000000000000000000:ℚ) (9135167301928,9136410778676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (324814033303/205579776000:ℚ) (26372258196061,26493166140500), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26564616610792,26687321296749)⟩,⟨powerIntervalFromScaled (490973901835473587/1000000000000000000:ℚ) (3510194982533,3515729120400), powerIntervalFromScaled (270330682310023321/500000000000000000:ℚ) (4045262618241,4050775458319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26151159339354,26270010344121), powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764)⟩,⟨powerIntervalFromScaled (468864016164773587/1000000000000000000:ℚ) (3280049125615,3285555666189), powerIntervalFromScaled (260726602660773321/500000000000000000:ℚ) (3835538544362,3841073263384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30349961053782,30509315846215), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30591340852629,30753112151268)⟩,⟨powerIntervalFromScaled (888744187607573587/1000000000000000000:ℚ) (8406493357467,8408689389898), powerIntervalFromScaled (473620225035973321/500000000000000000:ℚ) (9233292058799,9234400429349)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26564616610792,26687321296749), powerIntervalFromScaled (327044821429/205579776000:ℚ) (26757713723485,26882228720833)⟩,⟨powerIntervalFromScaled (98485774422537497/200000000000000000:ℚ) (3525514636750,3531049788523), powerIntervalFromScaled (542459840572043707/1000000000000000000:ℚ) (4065081773532,4070591686396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26374312605131,26495239703764), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26598467841453,26721489405533)⟩,⟨powerIntervalFromScaled (94679694309317497/200000000000000000:ℚ) (3326840424619,3332354490774), powerIntervalFromScaled (526385909042043707/1000000000000000000:ℚ) (3889054219706,3894584959026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30591340852629,30753112151268), powerIntervalFromScaled (10284286123/6046464000:ℚ) (30833731069835,30997938121312)⟩,⟨powerIntervalFromScaled (179020259259277497/200000000000000000:ℚ) (8495136999731,8497222066848), powerIntervalFromScaled (954030780619943707/1000000000000000000:ℚ) (9330867090807,9331839558165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (327044821429/205579776000:ℚ) (26757713723485,26882228720833), powerIntervalFromScaled (82040053873/51394944000:ℚ) (26951549837042,27077888746928)⟩,⟨powerIntervalFromScaled (15431095777927161/31250000000000000:ℚ) (3539918987131,3545455000847), powerIntervalFromScaled (544168943667599881/1000000000000000000:ℚ) (4083944788295,4089451780126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26598467841453,26721489405533), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085)⟩,⟨powerIntervalFromScaled (14933452396577161/31250000000000000:ℚ) (3373194835408,3378715380190), powerIntervalFromScaled (531256066883299881/1000000000000000000:ℚ) (3942123917608,3947649616108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (30833731069835,30997938121312), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31077132156887,31243794254786)⟩,⟨powerIntervalFromScaled (28168649985270911/31250000000000000:ℚ) (8583214768650,8585188201956), powerIntervalFromScaled (960759494453399881/1000000000000000000:ℚ) (9427880402876,9428716229317)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (26951549837042,27077888746928), powerIntervalFromScaled (65855121911/41115955200:ℚ) (27146125253456,27274301708221)⟩,⟨powerIntervalFromScaled (495072352351707849/1000000000000000000:ℚ) (3553402985934,3558939726583), powerIntervalFromScaled (272894266208725983/500000000000000000:ℚ) (4101845659998,4107349758557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26823625528421,26948759979085), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27049786144459,27177051952245)⟩,⟨powerIntervalFromScaled (482279921489607849/1000000000000000000:ℚ) (3419101574775,3424627590732), powerIntervalFromScaled (268031778409925983/500000000000000000:ℚ) (3994736295355,4000255935319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31077132156887,31243794254786), powerIntervalFromScaled (11742144531/6852659200:ℚ) (31321544563799,31490681048517)⟩,⟨powerIntervalFromScaled (907630584336207849/1000000000000000000:ℚ) (8670715449311,8672576635207), powerIntervalFromScaled (483713233223525983/500000000000000000:ℚ) (9524320152257,9525018658825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (65855121911/41115955200:ℚ) (27146125253456,27274301708221), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27341440273817,27471467936915)⟩,⟨powerIntervalFromScaled (248130303843535967/500000000000000000:ℚ) (3565961838617,3571499187062), powerIntervalFromScaled (547318466465938089/1000000000000000000:ℚ) (4118778633842,4124279887385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27049786144459,27177051952245), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022)⟩,⟨powerIntervalFromScaled (243313348393685967/500000000000000000:ℚ) (3464550067864,3470080586570), powerIntervalFromScaled (540808257876638089/1000000000000000000:ℚ) (4046880213271,4052392819901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (31321544563799,31490681048517), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31566968739122,31738598997739)⟩,⟨powerIntervalFromScaled (456901269360685967/500000000000000000:ℚ) (8757627977238,8759376356507), powerIntervalFromScaled (974031572548338089/1000000000000000000:ℚ) (9620174646403,9620735212404)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27341440273817,27471467936915), powerIntervalFromScaled (331506397681/205579776000:ℚ) (27537495198321,27669387764233)⟩,⟨powerIntervalFromScaled (248679852555685063/500000000000000000:ℚ) (3577591003201,3583128855093), powerIntervalFromScaled (137189651643282281/250000000000000000:ℚ) (4134738201974,4140236678164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27276950166322,27406365851022), powerIntervalFromScaled (649651937/403097600:ℚ) (27505118069107,27636702199614)⟩,⟨powerIntervalFromScaled (245455347180935063/500000000000000000:ℚ) (3509529943996,3515064035573), powerIntervalFromScaled (136372512527807281/250000000000000000:ℚ) (4098544730807,4104049371740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31566968739122,31738598997739), powerIntervalFromScaled (177431471839/102789888000:ℚ) (31813405129953,31987548596095)⟩,⟨powerIntervalFromScaled (459956275820935063/500000000000000000:ℚ) (8843941436289,8845576503588), powerIntervalFromScaled (245143672439832281/250000000000000000:ℚ) (9715432340891,9715854403388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (331506397681/205579776000:ℚ) (27537495198321,27669387764233), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (249184759915937231/500000000000000000:ℚ) (3588286189745,3593824454431), powerIntervalFromScaled (275054407298880057/500000000000000000:ℚ) (4149719102813,4155214887627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27505118069107,27636702199614), powerIntervalFromScaled (649651937/401523000:ℚ) (27734290326272,27868061520430)⟩,⟨powerIntervalFromScaled (247565903455237231/500000000000000000:ℚ) (3554031032700,3559567805328), powerIntervalFromScaled (275054407298880057/500000000000000000:ℚ) (4149719102813,4155214887627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (31813405129953,31987548596095), powerIntervalFromScaled (927505853/535364000:ℚ) (32060854181944,32237530335656)⟩,⟨powerIntervalFromScaled (462980256497537231/500000000000000000:ℚ) (8929645056616,8931166359965), powerIntervalFromScaled (493527848060180057/500000000000000000:ℚ) (9810081837437,9810364890745)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T7Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T7Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T7Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T7Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T7Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T7Pack4Fast.wy smallRowParametersB2T7Pack4Fast.wz smallRowParametersB2T7Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6761197273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3750293273129/8000000000000:ℚ)):ℝ)*|v|^p+(((11757/125000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6730235273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5254099273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-20803/250000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB2T6Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB2T7Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
