-- Prove2me | solution 1 for Hlawka310.small_row_band_1_packet_3_4_5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:47:20.416944+00:00
-- url     : https://prove2.me/submissions/3af543d2-94f0-4b4f-99f0-81faed81996f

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

def smallRowParametersB1T3Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6218567273129/8000000000000:ℚ),(3338167273129/8000000000000:ℚ),(196421/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (12240313/401523000:ℚ) (6112995036,6330138648)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (559486661446843423/1000000000000000000:ℚ) (4248726806562,4254246321047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (559686231/4282912000:ℚ) (133769036811,136519140471)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525219760867343423/1000000000000000000:ℚ) (3870804831860,3876381053012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (232871063/1606092000:ℚ) (166744541672,169995793603)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525219760867343423/1000000000000000000:ℚ) (3870804831860,3876381053012)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (6112995036,6330138648), powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168)⟩,⟨powerIntervalFromScaled (439737637529237463/1000000000000000000:ℚ) (2979141271432,2984617983978), powerIntervalFromScaled (867657097563242591/1000000000000000000:ℚ) (8112023965166,8114598755146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (133769036811,136519140471), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1256228638428,1268581477074)⟩,⟨powerIntervalFromScaled (386265194038637463/1000000000000000000:ℚ) (2460915771439,2466154505215), powerIntervalFromScaled (854891493385742591/1000000000000000000:ℚ) (7936724865927,7939507088000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (166744541672,169995793603), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (365014572624237463/1000000000000000000:ℚ) (2263988834718,2269095382542), powerIntervalFromScaled (851593942899642591/1000000000000000000:ℚ) (7891642956613,7894477581210)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1112039451527,1123620432175)⟩,⟨powerIntervalFromScaled (754101933904090937/1000000000000000000:ℚ) (6596902007822,6601065506303), powerIntervalFromScaled (859744764626929217/1000000000000000000:ℚ) (8003225548158,8005929763299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1256228638428,1268581477074), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1730462003139,1744840136738)⟩,⟨powerIntervalFromScaled (691979963447790937/1000000000000000000:ℚ) (5811770519058,5816556276085), powerIntervalFromScaled (806604743413129217/1000000000000000000:ℚ) (7284909661010,7288410644683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (1507694311/3212184000:ℚ) (2011904254114,2027179380490)⟩,⟨powerIntervalFromScaled (663746039072590937/1000000000000000000:ℚ) (5465660770407,5470670961435), powerIntervalFromScaled (785453355221829217/1000000000000000000:ℚ) (7005101418188,7008884276387)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1112039451527,1123620432175), powerIntervalFromScaled (497627963/1284873600:ℚ) (1338610002160,1351367972929)⟩,⟨powerIntervalFromScaled (19886706671890781/25000000000000000:ℚ) (7137147765030,7140799671478), powerIntervalFromScaled (424720873349897671/500000000000000000:ℚ) (7862264134714,7865132698969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1730462003139,1744840136738), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1997782148059,2013016938604)⟩,⟨powerIntervalFromScaled (18232584257703281/25000000000000000:ℚ) (6279655414911,6284088416076), powerIntervalFromScaled (393799745769297671/500000000000000000:ℚ) (7033331376432,7037086553252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (2011904254114,2027179380490), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2318109263751,2334148882913)⟩,⟨powerIntervalFromScaled (17429754396930781/25000000000000000:ℚ) (5876383752121,5881124092639), powerIntervalFromScaled (379727633220547671/500000000000000000:ℚ) (6666043889023,6670145543154)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1338610002160,1351367972929), powerIntervalFromScaled (674132563/1606092000:ℚ) (1587474507532,1601315881962)⟩,⟨powerIntervalFromScaled (799002593483827301/1000000000000000000:ℚ) (7183936693497,7187541307095), powerIntervalFromScaled (426427987731210959/500000000000000000:ℚ) (7908886868953,7911701495444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1997782148059,2013016938604), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2285461419607,2301429112450)⟩,⟨powerIntervalFromScaled (728991270435027301/1000000000000000000:ℚ) (6275694868819,6280131083476), powerIntervalFromScaled (393469380436260959/500000000000000000:ℚ) (7024636334250,7028400055474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2318109263751,2334148882913), powerIntervalFromScaled (429021187/803046000:ℚ) (2647312631663,2663960915255)⟩,⟨powerIntervalFromScaled (692738090154527301/1000000000000000000:ℚ) (5821157963558,5825937189485), powerIntervalFromScaled (377453024651660959/500000000000000000:ℚ) (6607272897055,6611427188960)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1587474507532,1601315881962), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1858849389983,1873661636142)⟩,⟨powerIntervalFromScaled (159592260838432283/200000000000000000:ℚ) (7170141446786,7173760052342), powerIntervalFromScaled (17034329248947429/20000000000000000:ℚ) (7893316484635,7896149170907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2285461419607,2301429112450), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2593655535235,2610218487479)⟩,⟨powerIntervalFromScaled (144861123811692283/200000000000000000:ℚ) (6216330663097,6220814589219), powerIntervalFromScaled (15638355424797429/20000000000000000:ℚ) (6958674563895,6962502571567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2647312631663,2663960915255), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2999687978949,3016773503282)⟩,⟨powerIntervalFromScaled (136730023495632283/200000000000000000:ℚ) (5708948388762,5713804169334), powerIntervalFromScaled (14914653000685429/20000000000000000:ℚ) (6489272761366,6493530339915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1858849389983,1873661636142), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2152936797095,2168589544021)⟩,⟨powerIntervalFromScaled (39617323180572179/50000000000000000:ℚ) (7095901849826,7099595061077), powerIntervalFromScaled (52876608456326839/62500000000000000:ℚ) (7815705855552,7818627865027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2593655535235,2610218487479), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2922511993969,2939519324641)⟩,⟨powerIntervalFromScaled (35762674277472179/50000000000000000:ℚ) (6102161133649,6106734396422), powerIntervalFromScaled (48284070048501839/62500000000000000:ℚ) (6836080954119,6840025918075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2999687978949,3016773503282), powerIntervalFromScaled (384895037/642436800:ℚ) (3375399875442,3392736343335)⟩,⟨powerIntervalFromScaled (33496589184002179/50000000000000000:ℚ) (5540903948302,5545868103784), powerIntervalFromScaled (45746367275289339/62500000000000000:ℚ) (6313170132010,6317575788814)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2152936797095,2168589544021), powerIntervalFromScaled (882523/1606092:ℚ) (2809997290784,2826873307367)⟩,⟨powerIntervalFromScaled (748102781278923191/1000000000000000000:ℚ) (6519694916778,6523926175263), powerIntervalFromScaled (34108687258381879/40000000000000000:ℚ) (7906989850512,7909806679803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2922511993969,2939519324641), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3642765959277,3660159321118)⟩,⟨powerIntervalFromScaled (664774179903823191/1000000000000000000:ℚ) (5478144105016,5483146766506), powerIntervalFromScaled (31030386470885879/40000000000000000:ℚ) (6878047955876,6881953254661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3375399875442,3392736343335), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (609322605185623191/1000000000000000000:ℚ) (4818137407326,4823476456088), powerIntervalFromScaled (29218834944993879/40000000000000000:ℚ) (6294478149099,6298899089873)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2809997290784,2826873307367), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (17112204343840441/40000000000000000:ℚ) (2860757343905,2866192692722), powerIntervalFromScaled (423345135460912769/500000000000000000:ℚ) (7824756127904,7827667781205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3642765959277,3660159321118), powerIntervalFromScaled (927505853/1070728000:ℚ) (7375500521676,7386098976672)⟩,⟨powerIntervalFromScaled (13142714950764441/40000000000000000:ℚ) (1938819887133,1943650023022), powerIntervalFromScaled (381706702036262769/500000000000000000:ℚ) (6717314718219,6721369810519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (8870952787164441/40000000000000000:ℚ) (1086213376957,1089876750219), powerIntervalFromScaled (353972404582062769/500000000000000000:ℚ) (6010478816017,6015121478494)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (429021187/401523000:ℚ) (11500087362742,11507707715343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7375500521676,7386098976672), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12497041306590,12510250537823)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18026087055843559/40000000000000000:ℚ) (3088768067435,3094276711201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11500087362742,11507707715343), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25489511608265879/40000000000000000:ℚ) (5146991245025,5152178731915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12497041306590,12510250537823), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19031857441449,19089991335835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (28865199790101879/40000000000000000:ℚ) (6182513689489,6187024410982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900)⟩,⟨powerIntervalFromScaled (36664949310590937/1000000000000000000:ℚ) (76524652832,77092305994), powerIntervalFromScaled (39477474250361879/40000000000000000:ℚ) (9808055320978,9808343638390)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22149382616956,22233017525797)⟩,⟨powerIntervalFromScaled (273440155652692207/1000000000000000000:ℚ) (1479014336891,1483307861678), powerIntervalFromScaled (836190149646542591/1000000000000000000:ℚ) (7682150210358,7685223190986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19031857441449,19089991335835), powerIntervalFromScaled (38011826377/25697472000:ℚ) (22843349668949,22932957754412)⟩,⟨powerIntervalFromScaled (357187363237992207/1000000000000000000:ℚ) (2192797342078,2197849817332), powerIntervalFromScaled (906184172508042591/1000000000000000000:ℚ) (8648482663099,8650387517145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900), powerIntervalFromScaled (252516587/160609200:ℚ) (25981015856718,26098847088389)⟩,⟨powerIntervalFromScaled (620356131599092207/1000000000000000000:ℚ) (4947282487476,4952565949688), powerIntervalFromScaled (1222773105905742591/1000000000000000000:ℚ) (13444565275404,13450611498782)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22149382616956,22233017525797), powerIntervalFromScaled (978180511/642436800:ℚ) (24280741018430,24383038404471)⟩,⟨powerIntervalFromScaled (14394015895386951/25000000000000000:ℚ) (4432130821622,4437604145247), powerIntervalFromScaled (223566727763722319/250000000000000000:ℚ) (8481366225151,8483485333342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (22843349668949,22932957754412), powerIntervalFromScaled (15834797987/10278988800:ℚ) (24886688020180,24994458072131)⟩,⟨powerIntervalFromScaled (16128933525369451/25000000000000000:ℚ) (5241550653115,5246688570484), powerIntervalFromScaled (238852219455222319/250000000000000000:ℚ) (9349756535247,9350710034252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (25981015856718,26098847088389), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28294915731081,28434736165931)⟩,⟨powerIntervalFromScaled (23973098994791951/25000000000000000:ℚ) (9400502632147,9401384122924), powerIntervalFromScaled (324859171800222319/250000000000000000:ℚ) (14703245256607,14711857349404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24280741018430,24383038404471), powerIntervalFromScaled (79676453/50190375:ℚ) (26515337159464,26638161606451)⟩,⟨powerIntervalFromScaled (685817443589037463/1000000000000000000:ℚ) (5735644645868,5740482513611), powerIntervalFromScaled (1026551459354667147/1000000000000000000:ℚ) (10393192975261,10393801851471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (24886688020180,24994458072131), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27022308146741,27149917862468)⟩,⟨powerIntervalFromScaled (746412143764037463/1000000000000000000:ℚ) (6497989820767,6502239879703), powerIntervalFromScaled (1077727084956367147/1000000000000000000:ℚ) (11164599175784,11166467609743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28294915731081,28434736165931), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30712880294201,30876646317526)⟩,⟨powerIntervalFromScaled (1087234914854137463/1000000000000000000:ℚ) (11309855741053,11311970600072), powerIntervalFromScaled (1450399930462167147/1000000000000000000:ℚ) (17284676146062,17299050183637)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26515337159464,26638161606451), powerIntervalFromScaled (10406976421/6424368000:ℚ) (27671498513460,27805302231233)⟩,⟨powerIntervalFromScaled (853995055354274169/1000000000000000000:ℚ) (7924461192175,7927257707859), powerIntervalFromScaled (1040039022298943423/1000000000000000000:ℚ) (10594779308643,10595709181168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27022308146741,27149917862468), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28124848475725,28263020978366)⟩,⟨powerIntervalFromScaled (904692154081974169/1000000000000000000:ℚ) (8627502636250,8629434658518), powerIntervalFromScaled (1085810897012243423/1000000000000000000:ℚ) (11288061907445,11290139611732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30712880294201,30876646317526), powerIntervalFromScaled (2228523133/1284873600:ℚ) (31961026776894,32137514853569)⟩,⟨powerIntervalFromScaled (1273749368827974169/1000000000000000000:ℚ) (14277491088326,14285216173132), powerIntervalFromScaled (1473260284532543423/1000000000000000000:ℚ) (17687098540304,17702426108045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (27671498513460,27805302231233), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28853646088083,28998914834472)⟩,⟨powerIntervalFromScaled (182363811422917607/200000000000000000:ℚ) (8727865238173,8729666599104), powerIntervalFromScaled (138000546554255621/125000000000000000:ℚ) (11567514048491,11570072980893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28124848475725,28263020978366), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29250607069621,29399778198313)⟩,⟨powerIntervalFromScaled (191430810668217607/200000000000000000:ℚ) (9374940027777,9375857843646), powerIntervalFromScaled (143011338602268121/125000000000000000:ℚ) (12190910608885,12194579721868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (31961026776894,32137514853569), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33235355462636,33425073237954)⟩,⟨powerIntervalFromScaled (268154376691597607/200000000000000000:ℚ) (15396710972999,15406807763143), powerIntervalFromScaled (193327526597780621/125000000000000000:ℚ) (18998337870502,19016867521471)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28853646088083,28998914834472), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30061836621551,30219062475639)⟩,⟨powerIntervalFromScaled (969720694352705501/1000000000000000000:ℚ) (9556922592929,9557579524529), powerIntervalFromScaled (1168084754561764279/1000000000000000000:ℚ) (12569033448842,12573399747354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29250607069621,29399778198313), powerIntervalFromScaled (2321328877/1370531840:ℚ) (30399631485109,30560242381071)⟩,⟨powerIntervalFromScaled (1009416792506505501/1000000000000000000:ℚ) (10138894042154,10139106485422), powerIntervalFromScaled (1202202745104964279/1000000000000000000:ℚ) (13113029937074,13118429502634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33235355462636,33425073237954), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34535919773965,34739380885257)⟩,⟨powerIntervalFromScaled (1407891631808005501/1000000000000000000:ℚ) (16544324964252,16556982272783), powerIntervalFromScaled (1620116595523564279/1000000000000000000:ℚ) (20341775231156,20363728561120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30061836621551,30219062475639), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31296125869179,31465807133964)⟩,⟨powerIntervalFromScaled (513847575599789277/500000000000000000:ℚ) (10410238489293,10410874279316), powerIntervalFromScaled (246454877690914139/200000000000000000:ℚ) (13598591947911,13604942851701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (30399631485109,30560242381071), powerIntervalFromScaled (44312500739/25697472000:ℚ) (31571968505094,31744465534944)⟩,⟨powerIntervalFromScaled (530737318777689277/500000000000000000:ℚ) (10917699623395,10919155815088), powerIntervalFromScaled (252028045710514139/200000000000000000:ℚ) (14053557358780,14060823624067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34535919773965,34739380885257), powerIntervalFromScaled (367743343/200761500:ℚ) (35862772267461,36080496257702)⟩,⟨powerIntervalFromScaled (737551733220489277/500000000000000000:ℚ) (17719674119445,17735079488475), powerIntervalFromScaled (338748660165674139/200000000000000000:ℚ) (21716736762700,21742334059694)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31296125869179,31465807133964), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32556568638843,32739209747213)⟩,⟨powerIntervalFromScaled (54286892694290769/50000000000000000:ℚ) (11286944384669,11289020185497), powerIntervalFromScaled (129656778868988253/100000000000000000:ℚ) (14655496099669,14664007768311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (31571968505094,31744465534944), powerIntervalFromScaled (180400340137/102789888000:ℚ) (32767664164959,32952498846486)⟩,⟨powerIntervalFromScaled (55666105873865769/50000000000000000:ℚ) (11711480449434,11714291323242), powerIntervalFromScaled (131789669861718253/100000000000000000:ℚ) (15011676129647,15020942555667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (35862772267461,36080496257702), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37215964663028,37448476897197)⟩,⟨powerIntervalFromScaled (77120124685700769/50000000000000000:ℚ) (18922138960917,18940478665391), powerIntervalFromScaled (176749450368828253/100000000000000000:ℚ) (23122586234096,23152046481232)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32556568638843,32739209747213), powerIntervalFromScaled (907578671/513949440:ℚ) (33196614471131,33385926554281)⟩,⟨powerIntervalFromScaled (294533206505871963/250000000000000000:ℚ) (12728477330044,12733142831916), powerIntervalFromScaled (323904842887084343/250000000000000000:ℚ) (14639721858235,14648200403113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (32767664164959,32952498846486), powerIntervalFromScaled (72790203491/41115955200:ℚ) (33374285672663,33565460089219)⟩,⟨powerIntervalFromScaled (299810594658771963/250000000000000000:ℚ) (13065536112870,13070844079224), powerIntervalFromScaled (328393181260534343/250000000000000000:ℚ) (14939247012230,14948358906473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37215964663028,37448476897197), powerIntervalFromScaled (24160745263/12848736000:ℚ) (37902454264648,38142559429801)⟩,⟨powerIntervalFromScaled (411018107110496963/250000000000000000:ℚ) (20785977319176,20809092855168), powerIntervalFromScaled (442820664775084343/250000000000000000:ℚ) (23195556217217,23225220593803)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (907578671/513949440:ℚ) (33196614471131,33385926554281), powerIntervalFromScaled (5724464303/3212184000:ℚ) (33843218824540,34039330248382)⟩,⟨powerIntervalFromScaled (1207849034878616383/1000000000000000000:ℚ) (13203767609676,13209342904002), powerIntervalFromScaled (331795330344207749/250000000000000000:ℚ) (15167577857946,15177178711018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (33374285672663,33565460089219), powerIntervalFromScaled (30591779553/17131648000:ℚ) (33986763777489,34184392707753)⟩,⟨powerIntervalFromScaled (1225616155031816383/1000000000000000000:ℚ) (13490595381290,13496732376901), powerIntervalFromScaled (335421891828482749/250000000000000000:ℚ) (15412188703952,15422319182227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (37902454264648,38142559429801), powerIntervalFromScaled (243691357/128487360:ℚ) (38595547871684,38843379455743)⟩,⟨powerIntervalFromScaled (1678433014230316383/1000000000000000000:ℚ) (21428452668785,21453274670702), powerIntervalFromScaled (451896560528232749/250000000000000000:ℚ) (23898583097366,23930231906105)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (33843218824540,34039330248382), powerIntervalFromScaled (23106247649/12848736000:ℚ) (34496388298237,34699428169844)⟩,⟨powerIntervalFromScaled (1237580843657439583/1000000000000000000:ℚ) (13684860056432,13691382769351), powerIntervalFromScaled (1358765337891064861/1000000000000000000:ℚ) (15701764153692,15712529245909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (33986763777489,34184392707753), powerIntervalFromScaled (370251691817/205579776000:ℚ) (34605104034512,34809302881204)⟩,⟨powerIntervalFromScaled (1251935338952339583/1000000000000000000:ℚ) (13919098112908,13926091487818), powerIntervalFromScaled (1369752809027064861/1000000000000000000:ℚ) (15888981798628,15900161521244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38595547871684,38843379455743), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39295251725957,39550943922217)⟩,⟨powerIntervalFromScaled (1712813748371839583/1000000000000000000:ℚ) (22077544687179,22104120524767), powerIntervalFromScaled (1843916913128364861/1000000000000000000:ℚ) (24608834198991,24642519824581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (34496388298237,34699428169844), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35156129438149,35366227600441)⟩,⟨powerIntervalFromScaled (633663873524620211/500000000000000000:ℚ) (14171684134044,14179191758759), powerIntervalFromScaled (695185421136905947/500000000000000000:ℚ) (16242209569720,16254180699175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (34605104034512,34809302881204), powerIntervalFromScaled (186701014499/102789888000:ℚ) (35229311956540,35440196742194)⟩,⟨powerIntervalFromScaled (639099660338370211/500000000000000000:ℚ) (14350959294221,14358836077426), powerIntervalFromScaled (698883878224555947/500000000000000000:ℚ) (16369538722005,16381798013622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39295251725957,39550943922217), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40001572021960,40265259724328)⟩,⟨powerIntervalFromScaled (873607044910620211/500000000000000000:ℚ) (22733187416149,22761564299610), powerIntervalFromScaled (940137027331255947/500000000000000000:ℚ) (25326242097261,25362016766855)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35156129438149,35366227600441), powerIntervalFromScaled (23523028523/12848736000:ℚ) (35822448737872,36039735764382)⟩,⟨powerIntervalFromScaled (40534039103087229/31250000000000000:ℚ) (14664171477388,14672701374163), powerIntervalFromScaled (1421997268983707459/1000000000000000000:ℚ) (16788845016325,16802063848200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (35229311956540,35440196742194), powerIntervalFromScaled (7383379729/4030976000:ℚ) (35859393014789,36077080377600)⟩,⟨powerIntervalFromScaled (1273835452283097/976562500000000:ℚ) (14786095898321,14794882799004), powerIntervalFromScaled (1425731730305507459/1000000000000000000:ℚ) (16853773841710,16867142692445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40001572021960,40265259724328), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40714514907616,40986333705927)⟩,⟨powerIntervalFromScaled (13919011794374151/7812500000000000:ℚ) (23395316537355,23425541517933), powerIntervalFromScaled (1916657063138207459/1000000000000000000:ℚ) (26050740985729,26088656769353)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (35822448737872,36039735764382), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (663432436893487231/500000000000000000:ℚ) (15162255769676,15171845165900), powerIntervalFromScaled (1453644065268910241/1000000000000000000:ℚ) (17341603376311,17356111442888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (35859393014789,36077080377600), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (665279650739337231/500000000000000000:ℚ) (15224426788597,15234150197396), powerIntervalFromScaled (1453644065268910241/1000000000000000000:ℚ) (17341603376311,17356111442888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40714514907616,40986333705927), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (908035745380687231/500000000000000000:ℚ) (24063869296043,24095989266632), powerIntervalFromScaled (1953065348383010241/1000000000000000000:ℚ) (26782266602979,26822375413974)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T3Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T3Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (461763727/1070728000:ℚ) (1681319261643,1695519472395)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (4253796047/12848736000:ℚ) (959892207052,970562044029)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (504779312692743423/1000000000000000000:ℚ) (3650828070895,3656411854677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (739617643/2141456000:ℚ) (1050006497712,1061228746317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (504779312692743423/1000000000000000000:ℚ) (3650828070895,3656411854677)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1681319261643,1695519472395), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2627834131289,2644452037640)⟩,⟨powerIntervalFromScaled (248678137982037463/1000000000000000000:ℚ) (1285908101216,1289914742389), powerIntervalFromScaled (135802786110872319/250000000000000000:ℚ) (4067816995606,4073370310116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (959892207052,970562044029), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1748849542946,1763292540547)⟩,⟨powerIntervalFromScaled (336794087691337463/1000000000000000000:ℚ) (2010789331087,2015687330462), powerIntervalFromScaled (153838462475647319/250000000000000000:ℚ) (4888595760840,4893905124664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1050006497712,1061228746317), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1934999949739,1950049656778)⟩,⟨powerIntervalFromScaled (318118376068237463/1000000000000000000:ℚ) (1848625038992,1853364379476), powerIntervalFromScaled (151585605209147319/250000000000000000:ℚ) (4783443846046,4788796939061)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2627834131289,2644452037640), powerIntervalFromScaled (499341369/856582400:ℚ) (3185167015569,3202402570340)⟩,⟨powerIntervalFromScaled (389141362059092207/1000000000000000000:ℚ) (2487972045672,2493227027251), powerIntervalFromScaled (531902559406231363/1000000000000000000:ℚ) (3943616520190,3949186006994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1748849542946,1763292540547), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2237404585569,2253262384030)⟩,⟨powerIntervalFromScaled (484055380690092207/1000000000000000000:ℚ) (3432070609074,3437641967145), powerIntervalFromScaled (619801018240531363/1000000000000000000:ℚ) (4940758800294,4946045194130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1934999949739,1950049656778), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2485023479906,2501397498442)⟩,⟨powerIntervalFromScaled (459241869248892207/1000000000000000000:ℚ) (3175934663530,3181464472783), powerIntervalFromScaled (601185977561231363/1000000000000000000:ℚ) (4723606335603,4728982753357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3185167015569,3202402570340), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820)⟩,⟨powerIntervalFromScaled (411087083143711731/1000000000000000000:ℚ) (2697516330634,2702882381749), powerIntervalFromScaled (549751695509942591/1000000000000000000:ℚ) (4140213863936,4145755086931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2237404585569,2253262384030), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2789894220582,2806744558899)⟩,⟨powerIntervalFromScaled (512090008335811731/1000000000000000000:ℚ) (3729028773852,3734612111390), powerIntervalFromScaled (644527938509942591/1000000000000000000:ℚ) (5234015360610,5239157323544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2485023479906,2501397498442), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490)⟩,⟨powerIntervalFromScaled (480231984476711731/1000000000000000000:ℚ) (3392188912130,3397755763808), powerIntervalFromScaled (619766049076242591/1000000000000000000:ℚ) (4940347935671,4945634513705)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4128016484481,4145280881172)⟩,⟨powerIntervalFromScaled (451935889004390937/1000000000000000000:ℚ) (3101745311632,3107257340408), powerIntervalFromScaled (521502683295312659/1000000000000000000:ℚ) (3830495099116,3836074157684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2789894220582,2806744558899), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3090368836883,3107534275148)⟩,⟨powerIntervalFromScaled (555710549606790937/1000000000000000000:ℚ) (4206528416420,4212056878257), powerIntervalFromScaled (622452319740412659/1000000000000000000:ℚ) (4971941814706,4977214077796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3447412728280,3464774035787)⟩,⟨powerIntervalFromScaled (519986573542890937/1000000000000000000:ℚ) (3814092695530,3819672724899), powerIntervalFromScaled (590627224005112659/1000000000000000000:ℚ) (4601836827201,4607257146031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4128016484481,4145280881172), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4471076109402,4488084886509)⟩,⟨powerIntervalFromScaled (112728122923782683/250000000000000000:ℚ) (3091398219688,3096907556181), powerIntervalFromScaled (519425958807829217/1000000000000000000:ℚ) (3808033282361,3813613643330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3090368836883,3107534275148), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3407123404494,3424471699208)⟩,⟨powerIntervalFromScaled (139318452606307683/250000000000000000:ℚ) (4223981566660,4229506405372), powerIntervalFromScaled (623190723567629217/1000000000000000000:ℚ) (4980637701198,4985905970753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3447412728280,3464774035787), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3805298243853,3822680483295)⟩,⟨powerIntervalFromScaled (129363233004132683/250000000000000000:ℚ) (3786732446267,3792313856707), powerIntervalFromScaled (587486334427929217/1000000000000000000:ℚ) (4565812140114,4571244516068)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4471076109402,4488084886509), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4828634844112,4845245183391)⟩,⟨powerIntervalFromScaled (11152013645735781/25000000000000000:ℚ) (3042695145145,3048191100609), powerIntervalFromScaled (256769040456147671/500000000000000000:ℚ) (3744581569611,3750164520190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3407123404494,3424471699208), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3740248119022,3757638820173)⟩,⟨powerIntervalFromScaled (13871029553780781/25000000000000000:ℚ) (4196832353536,4202362780774), powerIntervalFromScaled (309966675701547671/500000000000000000:ℚ) (4942313727149,4947599423415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3805298243853,3822680483295), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4181906138386,4199139004389)⟩,⟨powerIntervalFromScaled (12767279093240781/25000000000000000:ℚ) (3714024482434,3719608100050), powerIntervalFromScaled (290057933733597671/500000000000000000:ℚ) (4481634393839,4487093257251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4828634844112,4845245183391), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5200755979168,5216819206385)⟩,⟨powerIntervalFromScaled (437452261041527301/1000000000000000000:ℚ) (2956348482210,2961817794642), powerIntervalFromScaled (251926745633610959/500000000000000000:ℚ) (3640962865368,3646546526092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3740248119022,3757638820173), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4089829671483,4107114405915)⟩,⟨powerIntervalFromScaled (548422741088527301/1000000000000000000:ℚ) (4125470544981,4131014387132), powerIntervalFromScaled (306346081888110959/500000000000000000:ℚ) (4857460804200,4862783476724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4181906138386,4199139004389), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4577336720987,4594240692679)⟩,⟨powerIntervalFromScaled (499710112412127301/1000000000000000000:ℚ) (3596917906545,3602500521722), powerIntervalFromScaled (284263180919910959/500000000000000000:ℚ) (4350294592606,4355789977831)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5200755979168,5216819206385), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5587500849614,5602862595632)⟩,⟨powerIntervalFromScaled (85008241648632283/200000000000000000:ℚ) (2833557324318,2838982130169), powerIntervalFromScaled (9807766305675429/20000000000000000:ℚ) (3498457965537,3504035269897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4089829671483,4107114405915), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4455951527043,4472974260598)⟩,⟨powerIntervalFromScaled (107606008349312283/200000000000000000:ℚ) (4010760048840,4016321517715), powerIntervalFromScaled (12029618921045429/20000000000000000:ℚ) (4727022737081,4732397853914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4577336720987,4594240692679), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4991686526282,5008073175837)⟩,⟨powerIntervalFromScaled (96904030044532283/200000000000000000:ℚ) (3436928810663,3442500669485), powerIntervalFromScaled (11054604822037429/20000000000000000:ℚ) (4173318977431,4178854029626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5587500849614,5602862595632), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5988928959727,6003429311897)⟩,⟨powerIntervalFromScaled (20443124341192179/50000000000000000:ℚ) (2676028053486,2681383885101), powerIntervalFromScaled (29572536833633089/62500000000000000:ℚ) (3318823731016,3324380428990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4455951527043,4472974260598), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4838694171163,4855291451976)⟩,⟨powerIntervalFromScaled (26183813640797179/50000000000000000:ℚ) (3854050052058,3859627530282), powerIntervalFromScaled (36644720099701839/62500000000000000:ℚ) (4552406719073,4557843471854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4991686526282,5008073175837), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5425048605516,5440720884276)⟩,⟨powerIntervalFromScaled (23256666479297179/50000000000000000:ℚ) (3236169296374,3241711604836), powerIntervalFromScaled (33296376354458089/62500000000000000:ℚ) (3952793590415,3958362082971)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5988928959727,6003429311897), powerIntervalFromScaled (536919011/642436800:ℚ) (6836064429541,6848340786945)⟩,⟨powerIntervalFromScaled (345956033321123191/1000000000000000000:ℚ) (2091931242333,2096901070528), powerIntervalFromScaled (18764718607853879/40000000000000000:ℚ) (3277114188429,3282664020336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4838694171163,4855291451976), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5654350155667,5669577621930)⟩,⟨powerIntervalFromScaled (463832349822623191/1000000000000000000:ℚ) (3222836717500,3228376407024), powerIntervalFromScaled (23365657762109879/40000000000000000:ℚ) (4527547893609,4532992604177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5425048605516,5440720884276), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715)⟩,⟨powerIntervalFromScaled (394511600544123191/1000000000000000000:ℚ) (2538744026921,2544028296641), powerIntervalFromScaled (21020240024697879/40000000000000000:ℚ) (3873914572523,3879490548242)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6836064429541,6848340786945), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (222041778523062769/500000000000000000:ℚ) (3022639465074,3028129567568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5654350155667,5669577621930), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089)⟩,⟨powerIntervalFromScaled (4294780965096441/40000000000000000:ℚ) (372891889474,374756727459), powerIntervalFromScaled (281127492216762769/500000000000000000:ℚ) (4279748981022,4285261512149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (246386705296812769/500000000000000000:ℚ) (3523566423624,3529145476928)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15750765417904,15784714908879)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4507814908879/10000000000000:ℚ) (3090074534559,3095583522846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14622200710803,14648555195966)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1685827597983/5000000000000:ℚ) (2014058766134,2018959754482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16527698201322,16567102370499)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5290202370499/10000000000000:ℚ) (3912158997780,3917731646455)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15750765417904,15784714908879), powerIntervalFromScaled (574496653/428291200:ℚ) (18583479037009,18638137253856)⟩,⟨powerIntervalFromScaled (61004801919352283/200000000000000000:ℚ) (1737571036066,1742189365830), powerIntervalFromScaled (27057783462185879/40000000000000000:ℚ) (5620482043974,5625395826907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14622200710803,14648555195966), powerIntervalFromScaled (15788353/12092928:ℚ) (17552917483256,17599785094538)⟩,⟨powerIntervalFromScaled (38433507777332283/200000000000000000:ℚ) (879410992192,882659599734), powerIntervalFromScaled (22904374824913879/40000000000000000:ℚ) (4396422510338,4401905744568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16527698201322,16567102370499), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19861046989279,19925740558320)⟩,⟨powerIntervalFromScaled (76543457587712283/200000000000000000:ℚ) (2427671762729,2432889914194), powerIntervalFromScaled (32208196680041879/40000000000000000:ℚ) (7266282922257,7269803183192)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18583479037009,18638137253856), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20092465815535,20159019947613)⟩,⟨powerIntervalFromScaled (13339324196735781/25000000000000000:ℚ) (3961884314300,3967451790106), powerIntervalFromScaled (373619485219860959/500000000000000000:ℚ) (6508602052069,6512842932641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17552917483256,17599785094538), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19124150197316,19183005814841)⟩,⟨powerIntervalFromScaled (10762920312353281/25000000000000000:ℚ) (2887524755305,2892970096295), powerIntervalFromScaled (324818778581260959/500000000000000000:ℚ) (5295288994747,5300397586204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19861046989279,19925740558320), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21648830132737,21728220976640)⟩,⟨powerIntervalFromScaled (16533244077410781/25000000000000000:ℚ) (5436359249895,5441386944686), powerIntervalFromScaled (452079536671210959/500000000000000000:ℚ) (8620010691761,8621952397055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20092465815535,20159019947613), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900)⟩,⟨powerIntervalFromScaled (620330558675090937/1000000000000000000:ℚ) (4946981893891,4952265491470), powerIntervalFromScaled (851153602345929217/1000000000000000000:ℚ) (7885629166595,7888470752083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19124150197316,19183005814841), powerIntervalFromScaled (9083191921/6424368000:ℚ) (20766392089498,20838436478810)⟩,⟨powerIntervalFromScaled (523498996853190937/1000000000000000000:ℚ) (3852127193241,3857704808675), powerIntervalFromScaled (760691255136929217/1000000000000000000:ℚ) (6682040419998,6686127610728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21648830132737,21728220976640), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23517842724562,23613352990830)⟩,⟨powerIntervalFromScaled (775966990395290937/1000000000000000000:ℚ) (6880757540418,6884660264875), powerIntervalFromScaled (1038182906338929217/1000000000000000000:ℚ) (10566964042260,10567849273520)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900), powerIntervalFromScaled (443741869/302323200:ℚ) (22472446099739,22558848974592)⟩,⟨powerIntervalFromScaled (185447912658762599/250000000000000000:ℚ) (6438788912603,6443089690405), powerIntervalFromScaled (868773294526042591/1000000000000000000:ℚ) (8127410194958,8129966502581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (20766392089498,20838436478810), powerIntervalFromScaled (29622717659/20557977600:ℚ) (21614237418445,21693336987959)⟩,⟨powerIntervalFromScaled (163019086769712599/250000000000000000:ℚ) (5324615261880,5329707500289), powerIntervalFromScaled (782222095862742591/1000000000000000000:ℚ) (6962666839531,6966490983171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23517842724562,23613352990830), powerIntervalFromScaled (4621328501/3023232000:ℚ) (24482920382081,24587035818696)⟩,⟨powerIntervalFromScaled (231805352646312599/250000000000000000:ℚ) (8946034831962,8947546155836), powerIntervalFromScaled (1071591978936442591/1000000000000000000:ℚ) (11071189668674,11072901151987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22472446099739,22558848974592), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23296961195319,23390528312826)⟩,⟨powerIntervalFromScaled (784629074199611731/1000000000000000000:ℚ) (6994268655512,6998062090239), powerIntervalFromScaled (91636183101973941/100000000000000000:ℚ) (8792032040772,8793748946014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (21614237418445,21693336987959), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22479948862234,22566416284798)⟩,⟨powerIntervalFromScaled (698808206070211731/1000000000000000000:ℚ) (5896496069929,5901222053231), powerIntervalFromScaled (83395062821693941/100000000000000000:ℚ) (7651843760924,7654950512418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (24482920382081,24587035818696), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25468436271130,25581526851593)⟩,⟨powerIntervalFromScaled (985676502433811731/1000000000000000000:ℚ) (9789599537634,9789915279178), powerIntervalFromScaled (113546168489643941/100000000000000000:ℚ) (12055833474818,12059257830138)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23296961195319,23390528312826), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24137119771718,24238130563925)⟩,⟨powerIntervalFromScaled (826606893390349227/1000000000000000000:ℚ) (7552734994865,7555950910929), powerIntervalFromScaled (963119028927631363/1000000000000000000:ℚ) (9461180960248,9461975804594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22479948862234,22566416284798), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23363563038050,23457715018197)⟩,⟨powerIntervalFromScaled (744905660081849227/1000000000000000000:ℚ) (6478668586676,6482935288798), powerIntervalFromScaled (885077474354831363/1000000000000000000:ℚ) (8353220318114,8355500343840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25468436271130,25581526851593), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26474432486236,26596872846439)⟩,⟨powerIntervalFromScaled (1043754400971449227/1000000000000000000:ℚ) (10650527351017,10651547028862), powerIntervalFromScaled (1198993257179031363/1000000000000000000:ℚ) (13061541921626,13066842196527)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24137119771718,24238130563925), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24563074419727,24667912836507)⟩,⟨powerIntervalFromScaled (889473483064418759/1000000000000000000:ℚ) (8414444012538,8416647526138), powerIntervalFromScaled (965653910232456387/1000000000000000000:ℚ) (9497906788709,9498648903351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23363563038050,23457715018197), powerIntervalFromScaled (62027952877/41115955200:ℚ) (23812094929769,23910209196827)⟩,⟨powerIntervalFromScaled (812117809697618759/1000000000000000000:ℚ) (7358417988471,7361842194056), powerIntervalFromScaled (889883546264456387/1000000000000000000:ℚ) (8420162334294,8422358667092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26474432486236,26596872846439), powerIntervalFromScaled (54847079153/34263296000:ℚ) (26985123681651,27112380858597)⟩,⟨powerIntervalFromScaled (1123204754516218759/1000000000000000000:ℚ) (11864797126631,11867879265172), powerIntervalFromScaled (1210100712441456387/1000000000000000000:ℚ) (13240008677945,13245654424783)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24563074419727,24667912836507), powerIntervalFromScaled (9916753669/6424368000:ℚ) (24992950749659,25101687844008)⟩,⟨powerIntervalFromScaled (910309061065792207/1000000000000000000:ℚ) (8706569995105,8708399226950), powerIntervalFromScaled (987889623489475501/1000000000000000000:ℚ) (9822014427026,9822281967146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (23812094929769,23910209196827), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24265115966929,24367273182618)⟩,⟨powerIntervalFromScaled (835211112069992207/1000000000000000000:ℚ) (7668896590609,7671984362244), powerIntervalFromScaled (914448157350475501/1000000000000000000:ℚ) (8764982927295,8766735521090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54847079153/34263296000:ℚ) (26985123681651,27112380858597), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27500950433294,27633119803774)⟩,⟨powerIntervalFromScaled (1152513987258192207/1000000000000000000:ℚ) (12323231393853,12327142478622), powerIntervalFromScaled (1241032819466075501/1000000000000000000:ℚ) (13741073310498,13747708421879)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (24992950749659,25101687844008), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25426752310229,25539459528057)⟩,⟨powerIntervalFromScaled (465462242672683291/500000000000000000:ℚ) (8998745445844,9000185479346), powerIntervalFromScaled (252477255853372319/250000000000000000:ℚ) (10146171129912,10146394783890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24265115966929,24367273182618), powerIntervalFromScaled (18570870559/12092928000:ℚ) (24722630562332,24828911876250)⟩,⟨powerIntervalFromScaled (429070503536183291/500000000000000000:ℚ) (7981230744641,7983960853217), powerIntervalFromScaled (234713564558197319/250000000000000000:ℚ) (9111954364934,9113239707653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27500950433294,27633119803774), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28021917813157,28159095318064)⟩,⟨powerIntervalFromScaled (590862226854433291/500000000000000000:ℚ) (12785625749032,12790399234369), powerIntervalFromScaled (317968150603547319/250000000000000000:ℚ) (14246542140623,14254203493609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25426752310229,25539459528057), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25864482624386,25981231801981)⟩,⟨powerIntervalFromScaled (475659222590849629/500000000000000000:ℚ) (9290815596882,9291852208723), powerIntervalFromScaled (206342125376078439/200000000000000000:ℚ) (10470155737363,10470886469524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (24722630562332,24828911876250), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25184643093993,25295130140207)⟩,⟨powerIntervalFromScaled (440453135195999629/500000000000000000:ℚ) (8295260592081,8297612424625), powerIntervalFromScaled (192620092140598439/200000000000000000:ℚ) (9460912109210,9461707338769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28021917813157,28159095318064), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28548030853063,28690312993426)⟩,⟨powerIntervalFromScaled (605417497737249629/500000000000000000:ℚ) (13251833949456,13257502717272), powerIntervalFromScaled (260523749204978439/200000000000000000:ℚ) (14756264760455,14764988638324)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25864482624386,25981231801981), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26306145189698,26427008551234)⟩,⟨powerIntervalFromScaled (242872415763657483/250000000000000000:ℚ) (9582629931772,9583249584780), powerIntervalFromScaled (210658597756081449/200000000000000000:ℚ) (10794079323150,10795332288883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25184643093993,25295130140207), powerIntervalFromScaled (321269834621/205579776000:ℚ) (25651157905718,25765932799399)⟩,⟨powerIntervalFromScaled (225876427503832483/250000000000000000:ℚ) (8610831144451,8612784700481), powerIntervalFromScaled (197437082719381449/200000000000000000:ℚ) (9811696348639,9811979249498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28548030853063,28690312993426), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29079294545335,29226778378411)⟩,⟨powerIntervalFromScaled (309961121480582483/250000000000000000:ℚ) (13721713710788,13728310073042), powerIntervalFromScaled (266653994299621449/200000000000000000:ℚ) (15270094646998,15279916741334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26306145189698,26427008551234), powerIntervalFromScaled (819326371/513949440:ℚ) (26751743478747,26876793633819)⟩,⟨powerIntervalFromScaled (24785922327241951/25000000000000000:ℚ) (9874041982648,9874231818539), powerIntervalFromScaled (134331837526063271/125000000000000000:ℚ) (11117789414610,11119579047541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (25651157905718,25765932799399), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26122179307667,26241324641785)⟩,⟨powerIntervalFromScaled (23148454117291951/25000000000000000:ℚ) (8927791991364,8929327878989), powerIntervalFromScaled (126388475125638271/125000000000000000:ℚ) (10163900725151,10164151725669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29079294545335,29226778378411), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29615713843450,29768496978877)⟩,⟨powerIntervalFromScaled (31718795716334451/25000000000000000:ℚ) (14195126486381,14202682187690), powerIntervalFromScaled (170478129339288271/125000000000000000:ℚ) (15787888951796,15798844364718)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (89/128:ℚ) (4628301884959,4645151448016)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26751743478747,26876793633819), powerIntervalFromScaled (164514926137/102789888000:ℚ) (26976019598113,27103190498331)⟩,⟨powerIntervalFromScaled (63978454014586481/62500000000000000:ℚ) (10350068323750,10350609298883), powerIntervalFromScaled (1073054348542667147/1000000000000000000:ℚ) (11093432007202,11095180754645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26122179307667,26241324641785), powerIntervalFromScaled (650887221919/411159552000:ℚ) (26359381317835,26480742992955)⟩,⟨powerIntervalFromScaled (60043677945336481/62500000000000000:ℚ) (9426159640146,9427004565818), powerIntervalFromScaled (1010809598005067147/1000000000000000000:ℚ) (10159489456745,10159733648821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29615713843450,29768496978877), powerIntervalFromScaled (345397825453/205579776000:ℚ) (29885858382194,30041327943996)⟩,⟨powerIntervalFromScaled (81878268793980231/62500000000000000:ℚ) (14880360801804,14889347452706), powerIntervalFromScaled (1366868093109167147/1000000000000000000:ℚ) (15839759736562,15850830120185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4628301884959,4645151448016), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (26976019598113,27103190498331), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27201280939496,27330590880698)⟩,⟨powerIntervalFromScaled (1033586531546719647/1000000000000000000:ℚ) (10498184948454,10498960273708), powerIntervalFromScaled (1083440112804858529/1000000000000000000:ℚ) (11251808222341,11253824262238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (26359381317835,26480742992955), powerIntervalFromScaled (326834869739/205579776000:ℚ) (26597711576901,26721310418967)⟩,⟨powerIntervalFromScaled (971922703518919647/1000000000000000000:ℚ) (9588926426059,9589536932493), powerIntervalFromScaled (1022512066631758529/1000000000000000000:ℚ) (10333061817492,10333576090460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345397825453/205579776000:ℚ) (29885858382194,30041327943996), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30157293662674,30315474258691)⟩,⟨powerIntervalFromScaled (1324570409954819647/1000000000000000000:ℚ) (15123684862068,15133191311836), powerIntervalFromScaled (1381928450604158529/1000000000000000000:ℚ) (16097273784494,16108918755828)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27201280939496,27330590880698), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27427527930108,27558995255628)⟩,⟨powerIntervalFromScaled (1043461243713674163/1000000000000000000:ℚ) (10646125215531,10647137785737), powerIntervalFromScaled (1093769822998941951/1000000000000000000:ℚ) (11410041608116,11412328086964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (26597711576901,26721310418967), powerIntervalFromScaled (656452257037/411159552000:ℚ) (26837170614415,26963027508186)⟩,⟨powerIntervalFromScaled (983104307454174163/1000000000000000000:ℚ) (9751968726748,9752340221945), powerIntervalFromScaled (1034173048254741951/1000000000000000000:ℚ) (10506953434462,10507742733340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30157293662674,30315474258691), powerIntervalFromScaled (348364252823/205579776000:ℚ) (30430020293427,30590936599493)⟩,⟨powerIntervalFromScaled (1339062516031474163/1000000000000000000:ℚ) (15367831013193,15377865007866), powerIntervalFromScaled (1396963957385441951/1000000000000000000:ℚ) (16355686841368,16367914711099)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27427527930108,27558995255628), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27654760995665,27788404096194)⟩,⟨powerIntervalFromScaled (42131170193741741/40000000000000000:ℚ) (10793872190360,10795124817377), powerIntervalFromScaled (220808663303176289/200000000000000000:ℚ) (11568114576209,11570674553897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (26837170614415,26963027508186), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27077758957922,27205894846778)⟩,⟨powerIntervalFromScaled (39769740930969741/40000000000000000:ℚ) (9915269208415,9915397175646), powerIntervalFromScaled (209158478314856289/200000000000000000:ℚ) (10681146533022,10682215724783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (30430020293427,30590936599493), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30704038880682,30867715640396)⟩,⟨powerIntervalFromScaled (54141139647017741/40000000000000000:ℚ) (15612783136173,15623352351324), powerIntervalFromScaled (282394894187216289/200000000000000000:ℚ) (16614982357382,16627801364026)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27654760995665,27788404096194), powerIntervalFromScaled (11140902259/6852659200:ℚ) (27882980560401,28018817873838)⟩,⟨powerIntervalFromScaled (132880052591516109/125000000000000000:ℚ) (10941409151024,10942904564218), powerIntervalFromScaled (1114260432625787633/1000000000000000000:ℚ) (11726009750641,11728846200906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27077758957922,27205894846778), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27319477132982,27449913018727)⟩,⟨powerIntervalFromScaled (125667527119728609/125000000000000000:ℚ) (10078690764605,10078810767096), powerIntervalFromScaled (1057369947114687633/1000000000000000000:ℚ) (10855623566020,10856977439863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30704038880682,30867715640396), powerIntervalFromScaled (117110226731/68526592000:ℚ) (30979350028376,31145812052869)⟩,⟨powerIntervalFromScaled (170996026154228609/125000000000000000:ℚ) (15858525302491,15869637343412), powerIntervalFromScaled (1426959850528887633/1000000000000000000:ℚ) (16875143972075,16888562282135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (27882980560401,28018817873838), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28112187047082,28250237058386)⟩,⟨powerIntervalFromScaled (107274459882490751/100000000000000000:ℚ) (11088719583954,11090460430678), powerIntervalFromScaled (70276313277376969/62500000000000000:ℚ) (11883709963518,11886825774410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27319477132982,27449913018727), powerIntervalFromScaled (332399904857/205579776000:ℚ) (27562325663186,27695082605850)⟩,⟨powerIntervalFromScaled (101639425608300751/100000000000000000:ℚ) (10242204183457,10242576522724), powerIntervalFromScaled (66806597949026969/62500000000000000:ℚ) (11030367208039,11032010475664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (30979350028376,31145812052869), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31255954338167,31425226505883)⟩,⟨powerIntervalFromScaled (138238154562240751/100000000000000000:ℚ) (16105041769397,16116704171288), powerIntervalFromScaled (90119997324233219/62500000000000000:ℚ) (17136155509736,17150181217874)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28112187047082,28250237058386), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28342380877010,28482662118059)⟩,⟨powerIntervalFromScaled (1082391648182910677/1000000000000000000:ℚ) (11235787179750,11237776025830), powerIntervalFromScaled (226904979772326961/200000000000000000:ℚ) (12041198250910,12044596225259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (27562325663186,27695082605850), powerIntervalFromScaled (667582327273/411159552000:ℚ) (27806305070169,27941404187819)⟩,⟨powerIntervalFromScaled (1027405509793310677/1000000000000000000:ℚ) (10405920844788,10406549813499), powerIntervalFromScaled (216079821167526961/200000000000000000:ℚ) (11205360349883,11207297645768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31255954338167,31425226505883), powerIntervalFromScaled (354297107563/205579776000:ℚ) (31533852409462,31705959665928)⟩,⟨powerIntervalFromScaled (1396768377291410677/1000000000000000000:ℚ) (16352316975395,16364537203555), powerIntervalFromScaled (291370930729706961/200000000000000000:ℚ) (17398000974976,17412642104174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28342380877010,28482662118059), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28573562470041,28716093519487)⟩,⟨powerIntervalFromScaled (1091981429447037463/1000000000000000000:ℚ) (11382595829130,11384835159347), powerIntervalFromScaled (572285968283318523/500000000000000000:ℚ) (12198457848887,12202140704770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (27806305070169,27941404187819), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28051415873624,28188878342172)⟩,⟨powerIntervalFromScaled (1038373848762937463/1000000000000000000:ℚ) (10569824373687,10570714190416), powerIntervalFromScaled (545925209417568523/500000000000000000:ℚ) (11380586093271,11382821974952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (31533852409462,31705959665928), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31813044839426,31988012197033)⟩,⟨powerIntervalFromScaled (1411128582692237463/1000000000000000000:ℚ) (16600335535891,16613120985908), powerIntervalFromScaled (735881902160618523/500000000000000000:ℚ) (17660664548443,17675929050177)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28573562470041,28716093519487), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28805732244589,28950531727716)⟩,⟨powerIntervalFromScaled (68844612800390603/62500000000000000:ℚ) (11529129619055,11531621837637), powerIntervalFromScaled (1154561971947243423/1000000000000000000:ℚ) (12355472189701,12359442560913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28051415873624,28188878342172), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28297658591323,28437505644335)⟩,⟨powerIntervalFromScaled (65581196572784353/62500000000000000:ℚ) (10733898602539,10735053412068), powerIntervalFromScaled (1103259363609143423/1000000000000000000:ℚ) (11556027745771,11558566694126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31813044839426,31988012197033), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32093532223004,32271384760784)⟩,⟨powerIntervalFromScaled (89091377609046853/62500000000000000:ℚ) (16849082238992,16862440236937), powerIntervalFromScaled (1486647275254043423/1000000000000000000:ℚ) (17924130582725,17940026337131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28805732244589,28950531727716), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29038890617642,29185977206225)⟩,⟨powerIntervalFromScaled (55549431898218327/50000000000000000:ℚ) (11675372828970,11678120260077), powerIntervalFromScaled (116449485308608551/100000000000000000:ℚ) (12512224898104,12516485334630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28297658591323,28437505644335), powerIntervalFromScaled (13518597599/8223191040:ℚ) (28545033739127,28687286667633)⟩,⟨powerIntervalFromScaled (53009063631888327/50000000000000000:ℚ) (10898127566019,10899551439645), powerIntervalFromScaled (111462579922688551/100000000000000000:ℚ) (11731668815913,11734515235450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32093532223004,32271384760784), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32375315152937,32556078016344)⟩,⟨powerIntervalFromScaled (71988431790293327/50000000000000000:ℚ) (17098542041471,17112479844095), powerIntervalFromScaled (150150493409798551/100000000000000000:ℚ) (18188383598378,18204918414426)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29038890617642,29185977206225), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29273038004768,29422430416932)⟩,⟨powerIntervalFromScaled (280101448527437837/250000000000000000:ℚ) (11821309927199,11824314815416), powerIntervalFromScaled (587185214859536743/500000000000000000:ℚ) (12668699787790,12673252756281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (28545033739127,28687286667633), powerIntervalFromScaled (39924258677/24185856000:ℚ) (28793541831005,28938221983313)⟩,⟨powerIntervalFromScaled (267755026564562837/250000000000000000:ℚ) (11062495496285,11064192432124), powerIntervalFromScaled (562974793178586743/500000000000000000:ℚ) (11907493008514,11910651227663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32375315152937,32556078016344), powerIntervalFromScaled (120076654101/68526592000:ℚ) (32658394219782,32842092620476)⟩,⟨powerIntervalFromScaled (363512061909812837/250000000000000000:ℚ) (17348700064874,17363224859801), powerIntervalFromScaled (758168325036736743/500000000000000000:ℚ) (18453408280115,18470589895788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29273038004768,29422430416932), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29508174820127,29659891820208)⟩,⟨powerIntervalFromScaled (1129765139884674169/1000000000000000000:ℚ) (11966925567455,11970190078282), powerIntervalFromScaled (592094276600749719/500000000000000000:ℚ) (12824880857966,12829728742214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (28793541831005,28938221983313), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29043183379042,29190312160552)⟩,⟨powerIntervalFromScaled (1081815522508374169/1000000000000000000:ℚ) (11226986818366,11228960741665), powerIntervalFromScaled (568615293617949719/500000000000000000:ℚ) (12083484220157,12086958491562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (32658394219782,32842092620476), powerIntervalFromScaled (90428293997/51394944000:ℚ) (32942770011924,33129429227553)⟩,⟨powerIntervalFromScaled (1468300761386074169/1000000000000000000:ℚ) (17599541591771,17614660497697), powerIntervalFromScaled (765571146967999719/500000000000000000:ℚ) (18719189473100,18737025555564)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29508174820127,29659891820208), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29744301476483,29898361874889)⟩,⟨powerIntervalFromScaled (1139066543356177127/1000000000000000000:ℚ) (12112204585477,12115730805826), powerIntervalFromScaled (149243634559468121/125000000000000000:ℚ) (12980752290046,12985897391462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29043183379042,29190312160552), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29293958893463,29443557766481)⟩,⟨powerIntervalFromScaled (1092567399247677127/1000000000000000000:ℚ) (11391586145714,11393840909163), powerIntervalFromScaled (143558583204368121/125000000000000000:ℚ) (12259626534879,12263421035691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (32942770011924,33129429227553), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33228443115599,33418088489584)⟩,⟨powerIntervalFromScaled (1482526062535877127/1000000000000000000:ℚ) (17851052062127,17866772129015), powerIntervalFromScaled (193240217243155621/125000000000000000:ℚ) (18985712179410,19004210325193)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29744301476483,29898361874889), powerIntervalFromScaled (1695690209/1007744000:ℚ) (29981418385210,30137841038284)⟩,⟨powerIntervalFromScaled (1148309873987503357/1000000000000000000:ℚ) (12257131995784,12260921934469), powerIntervalFromScaled (1203651854038927107/1000000000000000000:ℚ) (13136298444449,13141742982546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29293958893463,29443557766481), powerIntervalFromScaled (343529975093/205579776000:ℚ) (29545868882638,29697959366196)⟩,⟨powerIntervalFromScaled (1103275615685503357/1000000000000000000:ℚ) (11556278275951,11558817659996), powerIntervalFromScaled (1159663686830127107/1000000000000000000:ℚ) (12435904219992,12440023052170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33228443115599,33418088489584), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33515414114904,33708071056229)⟩,⟨powerIntervalFromScaled (1496724037899103357/1000000000000000000:ℚ) (18103217069808,18119545279093), powerIntervalFromScaled (1560674855833427107/1000000000000000000:ℚ) (19252961554588,19272129289762)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (29981418385210,30137841038284), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30219525956305,30378329766187)⟩,⟨powerIntervalFromScaled (289373750652654381/250000000000000000:ℚ) (12401692988537,12405748576776), powerIntervalFromScaled (1213296741912297457/1000000000000000000:ℚ) (13291503857511,13297249970382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (29545868882638,29697959366196), powerIntervalFromScaled (137968493549/82231910400:ℚ) (29798913853102,29953517522772)⟩,⟨powerIntervalFromScaled (278485013088354381/250000000000000000:ℚ) (11721048186753,11723875899914), powerIntervalFromScaled (1170815517570797457/1000000000000000000:ℚ) (12612301722071,12616748912680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33515414114904,33708071056229), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33803683591821,33999377574817)⟩,⟨powerIntervalFromScaled (377723643895004381/250000000000000000:ℚ) (18356022359214,18372965623996), powerIntervalFromScaled (1575401522775297457/1000000000000000000:ℚ) (19520922904332,19540767684686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30219525956305,30378329766187), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30458624598396,30619828512888)⟩,⟨powerIntervalFromScaled (233324360279817607/200000000000000000:ℚ) (12545872926511,12550196018416), powerIntervalFromScaled (305720899402832679/250000000000000000:ℚ) (13446353238505,13452402983308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (29798913853102,29953517522772), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30053094309570,30210232797285)⟩,⟨powerIntervalFromScaled (224912118215757607/200000000000000000:ℚ) (11885881031902,11889000711089), powerIntervalFromScaled (295481006512757679/250000000000000000:ℚ) (12788803663104,12793583164620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33803683591821,33999377574817), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34093252126224,34292008690364)⟩,⟨powerIntervalFromScaled (305007512990137607/200000000000000000:ℚ) (18609453822013,18627018987262), powerIntervalFromScaled (397525403839732679/250000000000000000:ℚ) (19789581681287,19810110892515)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30458624598396,30619828512888), powerIntervalFromScaled (58303119043/34263296000:ℚ) (30698714718753,30862337731185)⟩,⟨powerIntervalFromScaled (293922535960596581/250000000000000000:ℚ) (12689657342168,12694249715248), powerIntervalFromScaled (1232412280116364279/1000000000000000000:ℚ) (13600831466749,13607186820193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30053094309570,30210232797285), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30308410754945,30468105748819)⟩,⟨powerIntervalFromScaled (283784278739946581/250000000000000000:ℚ) (12050762137493,12054177348324), powerIntervalFromScaled (1192989081879764279/1000000000000000000:ℚ) (12965394836752,12970510527363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34093252126224,34292008690364), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34384120295905,34585965045593)⟩,⟨powerIntervalFromScaled (384788224156296581/250000000000000000:ℚ) (18863497493993,18881691336750), powerIntervalFromScaled (1604775011557164279/1000000000000000000:ℚ) (20058923481950,20080144439829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (30698714718753,30862337731185), powerIntervalFromScaled (87779504533/51394944000:ℚ) (30939796723297,31105857872392)⟩,⟨powerIntervalFromScaled (148087488090046671/125000000000000000:ℚ) (12833031934826,12837895290486), powerIntervalFromScaled (620941324922264687/500000000000000000:ℚ) (13754923588822,13761586447649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30308410754945,30468105748819), powerIntervalFromScaled (349095010211/205579776000:ℚ) (30564863690336,30727136934487)⟩,⟨powerIntervalFromScaled (143208688542446671/125000000000000000:ℚ) (12215676998250,12219391235377), powerIntervalFromScaled (602005278027014687/500000000000000000:ℚ) (13142060204779,13147515888693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34384120295905,34585965045593), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34676288676583,34881247280946)⟩,⟨powerIntervalFromScaled (194155057804446671/125000000000000000:ℚ) (19118139552030,19136968781607), powerIntervalFromScaled (809710795349964687/500000000000000000:ℚ) (20328934043670,20350853994244)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (30939796723297,31105857872392), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31181871016608,31350389386349)⟩,⟨powerIntervalFromScaled (596825480039413331/500000000000000000:ℚ) (12975982567926,12981118531965), powerIntervalFromScaled (1251294568621994967/1000000000000000000:ℚ) (13908614815857,13915586997334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (30564863690336,30727136934487), powerIntervalFromScaled (700972537981/411159552000:ℚ) (30822453615070,30987326909443)⟩,⟨powerIntervalFromScaled (578078828391363331/500000000000000000:ℚ) (12380611274009,12384627961434), powerIntervalFromScaled (1214988320931394967/1000000000000000000:ℚ) (13318784893585,13324584301335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34676288676583,34881247280946), powerIntervalFromScaled (372095671783/205579776000:ℚ) (34969757841921,35177856034606)⟩,⟨powerIntervalFromScaled (783650077703713331/500000000000000000:ℚ) (19373366311137,19392837569321), powerIntervalFromScaled (1634041233447694967/1000000000000000000:ℚ) (20599599241760,20622225361524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31181871016608,31350389386349), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31424938001938,31595932721435)⟩,⟨powerIntervalFromScaled (1202543187205205501/1000000000000000000:ℚ) (13118495266380,13123905389491), powerIntervalFromScaled (25212957993146021/20000000000000000:ℚ) (14061890520936,14069173763338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (30822453615070,30987326909443), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31081181026709,31248676226899)⟩,⟨powerIntervalFromScaled (1166601447051405501/1000000000000000000:ℚ) (12545550786306,12549873277708), powerIntervalFromScaled (24518445004074021/20000000000000000:ℚ) (13495554190873,13501700979627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (34969757841921,35177856034606), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35264528363544,35475791942514)⟩,⟨powerIntervalFromScaled (1581331869736505501/1000000000000000000:ℚ) (19629164221617,19649284082872), powerIntervalFromScaled (32972676435304021/20000000000000000:ℚ) (20870905086687,20894244482770)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31424938001938,31595932721435), powerIntervalFromScaled (177507964877/102789888000:ℚ) (31668998081215,31842488324577)⟩,⟨powerIntervalFromScaled (605688232302909207/500000000000000000:ℚ) (13260556214015,13266241972288), powerIntervalFromScaled (253988501503174139/200000000000000000:ℚ) (14214736236561,14222332199664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31081181026709,31248676226899), powerIntervalFromScaled (706537573099/411159552000:ℚ) (31341046421058,31511185438137)⟩,⟨powerIntervalFromScaled (588500383541459207/500000000000000000:ℚ) (12710481515098,12715113094157), powerIntervalFromScaled (247362443774374139/200000000000000000:ℚ) (13672353542431,13678851296305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35264528363544,35475791942514), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35560600811051,35775055638381)⟩,⟨powerIntervalFromScaled (797667750383209207/500000000000000000:ℚ) (19885519866317,19906294837990), powerIntervalFromScaled (332639847779254139/200000000000000000:ℚ) (21142837721364,21166897431718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (31668998081215,31842488324577), powerIntervalFromScaled (89078808407/51394944000:ℚ) (31914051655059,32090056641258)⟩,⟨powerIntervalFromScaled (1220150671982654443/1000000000000000000:ℚ) (13402151751087,13408114546511), powerIntervalFromScaled (1279178258093858263/1000000000000000000:ℚ) (14367137652200,14375047917772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (31341046421058,31511185438137), powerIntervalFromScaled (354660045329/205579776000:ℚ) (31602050292179,31774855092522)⟩,⟨powerIntervalFromScaled (1187355505966954443/1000000000000000000:ℚ) (12875389595586,12880333476309), powerIntervalFromScaled (1247658103220258263/1000000000000000000:ℚ) (13849168549017,13856020779383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35560600811051,35775055638381), powerIntervalFromScaled (188272656419/102789888000:ℚ) (35857975752034,36075647753710)⟩,⟨powerIntervalFromScaled (1609310944966254443/1000000000000000000:ℚ) (20142419957960,20163856480481), powerIntervalFromScaled (1677737369339058263/1000000000000000000:ℚ) (21415383418522,21440170412104)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (31914051655059,32090056641258), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32160099122783,32338638115531)⟩,⟨powerIntervalFromScaled (245773138042440761/200000000000000000:ℚ) (13543268371893,13549509532860), powerIntervalFromScaled (1288355018594176379/1000000000000000000:ℚ) (14519080611924,14527306684213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (31602050292179,31774855092522), powerIntervalFromScaled (712102608217/411159552000:ℚ) (31864193132408,32039685737522)⟩,⟨powerIntervalFromScaled (239533110784840761/200000000000000000:ℚ) (13040261315161,13045520642207), powerIntervalFromScaled (1258459780793276379/1000000000000000000:ℚ) (14025984963366,14033195109168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (35857975752034,36075647753710), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36156653752089,36377568917809)⟩,⟨powerIntervalFromScaled (324651619981940761/200000000000000000:ℚ) (20399851336571,20421955783660), powerIntervalFromScaled (1692248098821976379/1000000000000000000:ℚ) (21688528578163,21714049755124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32160099122783,32338638115531), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32407140882410,32588233190022)⟩,⟨powerIntervalFromScaled (618760700661389277/500000000000000000:ℚ) (13683892722429,13690413504235), powerIntervalFromScaled (324368164375609457/250000000000000000:ℚ) (14670551112105,14679094418334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (31864193132408,32039685737522), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32127475432363,32305677918716)⟩,⟨powerIntervalFromScaled (603965401142639277/500000000000000000:ℚ) (13205083110444,13210660959454), powerIntervalFromScaled (317304282592959457/250000000000000000:ℚ) (14202788687291,14210360115357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36156653752089,36377568917809), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36456635374833,36680819757809)⟩,⟨powerIntervalFromScaled (818588432126689277/500000000000000000:ℚ) (20657800966967,20680579645836), powerIntervalFromScaled (426682828570284457/250000000000000000:ℚ) (21962259725110,21988521916983)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32407140882410,32588233190022), powerIntervalFromScaled (1440852581/822319104:ℚ) (32655177330675,32838842305950)⟩,⟨powerIntervalFromScaled (1246117688475012009/1000000000000000000:ℚ) (13824011598159,13830813183508), powerIntervalFromScaled (130653104456358253/100000000000000000:ℚ) (14821535299193,14830397190052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32127475432363,32305677918716), powerIntervalFromScaled (143533528667/82231910400:ℚ) (32391897680962,32572832179811)⟩,⟨powerIntervalFromScaled (1218151143470312009/1000000000000000000:ℚ) (13369841564440,13375740942363), powerIntervalFromScaled (127993003194968253/100000000000000000:ℚ) (14379565768870,14387501774229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36456635374833,36680819757809), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36757921181918,36985400898680)⟩,⟨powerIntervalFromScaled (1651067137717312009/1000000000000000000:ℚ) (20916255936349,20939715087908), powerIntervalFromScaled (172118690383658253/100000000000000000:ℚ) (22236563506600,22263573476484)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (32655177330675,32838842305950), powerIntervalFromScaled (30126037427/17131648000:ℚ) (32904208863038,33090465903125)⟩,⟨powerIntervalFromScaled (10037235487524159/8000000000000000:ℚ) (13963611941816,13970695441327), powerIntervalFromScaled (657765025379674639/500000000000000000:ℚ) (14972019467557,14981201217699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (32391897680962,32572832179811), powerIntervalFromScaled (360225080447/205579776000:ℚ) (32657460365427,32841149062655)⟩,⟨powerIntervalFromScaled (9826611767753759/8000000000000000:ℚ) (13534523403777,13540747249201), powerIntervalFromScaled (645299183356174639/500000000000000000:ℚ) (14556302399752,14564606205950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36757921181918,36985400898680), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37060511733047,37291312963243)⟩,⟨powerIntervalFromScaled (13319430568518559/8000000000000000:ℚ) (21175203451950,21199349251010), powerIntervalFromScaled (867807378385574639/500000000000000000:ℚ) (22511426689983,22539191132736)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (32904208863038,33090465903125), powerIntervalFromScaled (181405876499/102789888000:ℚ) (33154235873693,33343104419967)⟩,⟨powerIntervalFromScaled (252626305816535257/200000000000000000:ℚ) (14102680841297,14110047294007), powerIntervalFromScaled (1324469548285930403/1000000000000000000:ℚ) (15121990057393,15131492865927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (32657460365427,32841149062655), powerIntervalFromScaled (723232678453/411159552000:ℚ) (32924163971307,33110629107249)⟩,⟨powerIntervalFromScaled (247691335864315257/200000000000000000:ℚ) (13699115496029,13705666679509), powerIntervalFromScaled (1301222017014130403/1000000000000000000:ℚ) (14732984912519,14741659671934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37060511733047,37291312963243), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37364407585987,37598556572194)⟩,⟨powerIntervalFromScaled (335752363216715257/200000000000000000:ℚ) (21434630838765,21459469394246), powerIntervalFromScaled (1750014763508630403/1000000000000000000:ℚ) (22786836160473,22815361702897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (33154235873693,33343104419967), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33405258755572,33596758293510)⟩,⟨powerIntervalFromScaled (63577442716860769/50000000000000000:ℚ) (14241205527609,14248855901479), powerIntervalFromScaled (666674705266360063/500000000000000000:ℚ) (15271433652695,15281258643683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (32924163971307,33110629107249), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33192008982481,33381272851764)⟩,⟨powerIntervalFromScaled (62427083204930769/50000000000000000:ℚ) (13863604847152,13870486171543), powerIntervalFromScaled (655900433179060063/500000000000000000:ℚ) (14909599778167,14918648572332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37364407585987,37598556572194), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37669609296581,37907132344111)⟩,⟨powerIntervalFromScaled (84628301278330769/50000000000000000:ℚ) (21694525537344,21720062892478), powerIntervalFromScaled (882193407796410063/500000000000000000:ℚ) (23062778918967,23092072120001)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33405258755572,33596758293510), powerIntervalFromScaled (60901726791/34263296000:ℚ) (33657277900359,33851427959413)⟩,⟨powerIntervalFromScaled (1279906299193235041/1000000000000000000:ℚ) (14379173372882,14387108565302), powerIntervalFromScaled (335542378015384343/250000000000000000:ℚ) (15420336979295,15430485202247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33192008982481,33381272851764), powerIntervalFromScaled (728797713571/411159552000:ℚ) (33460995881177,33653080832551)⟩,⟨powerIntervalFromScaled (1258581321884135041/1000000000000000000:ℚ) (14027978598982,14035192799766), powerIntervalFromScaled (330583699843834343/250000000000000000:ℚ) (15086133603646,15095559443564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37669609296581,37907132344111), powerIntervalFromScaled (128975936211/68526592000:ℚ) (37976117418767,38217040895473)⟩,⟨powerIntervalFromScaled (1706341353294135041/1000000000000000000:ℚ) (21954875101650,21981117234184), powerIntervalFromScaled (444682701416884343/250000000000000000:ℚ) (23339242079943,23369309430848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (33657277900359,33851427959413), powerIntervalFromScaled (18335483231/10278988800:ℚ) (33910293698495,34107113851969)⟩,⟨powerIntervalFromScaled (322050938043771963/250000000000000000:ℚ) (14516571888438,14524792726735), powerIntervalFromScaled (270185945717107163/200000000000000000:ℚ) (15568686902937,15579159333311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (33460995881177,33653080832551), powerIntervalFromScaled (73158023113/41115955200:ℚ) (33731125147978,33926053584155)⟩,⟨powerIntervalFromScaled (317143887564221963/250000000000000000:ℚ) (14192224026817,14199773772437), powerIntervalFromScaled (266564740360827163/200000000000000000:ℚ) (15262573129481,15272378955944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (37976117418767,38217040895473), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38283932504587,38528282840677)⟩,⟨powerIntervalFromScaled (430021926003971963/250000000000000000:ℚ) (22215667196988,22242620019393), powerIntervalFromScaled (358609325491267163/200000000000000000:ℚ) (23616212869398,23647060793948)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (33910293698495,34107113851969), powerIntervalFromScaled (10823793191/6046464000:ℚ) (34164306539188,34363816404114)⟩,⟨powerIntervalFromScaled (64822055141241903/50000000000000000:ℚ) (14653388722929,14661895964870), powerIntervalFromScaled (339907484237507749/250000000000000000:ℚ) (15716470427442,15727267967138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (33731125147978,33926053584155), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34002397261838,34200191639327)⟩,⟨powerIntervalFromScaled (63926212388656903/50000000000000000:ℚ) (14356328537088,14364216429281), powerIntervalFromScaled (335816865117832749/250000000000000000:ℚ) (15438905227473,15449093911388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38283932504587,38528282840677), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38593055104205,38840858792048)⟩,⟨powerIntervalFromScaled (86690249171701903/50000000000000000:ℚ) (22476889597995,22504558957667), powerIntervalFromScaled (451833543935857749/250000000000000000:ℚ) (23893678622860,23925313477536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (34164306539188,34363816404114), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34419316810419,34621536047437)⟩,⟨powerIntervalFromScaled (1304618241684316383/1000000000000000000:ℚ) (14789611660509,14798405994812), powerIntervalFromScaled (342067503778215899/250000000000000000:ℚ) (15863674692899,15874798170760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34002397261838,34200191639327), powerIntervalFromScaled (92143158281/51394944000:ℚ) (34274812700093,34475495529039)⟩,⟨powerIntervalFromScaled (1288427313949316383/1000000000000000000:ℚ) (14520279665087,14528508239214), powerIntervalFromScaled (338416490818265899/250000000000000000:ℚ) (15615116898478,15625691241183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38593055104205,38840858792048), powerIntervalFromScaled (16307393737/8565824000:ℚ) (38903485765917,39154769359858)⟩,⟨powerIntervalFromScaled (1747493098186016383/1000000000000000000:ℚ) (22738530186677,22766921866146), powerIntervalFromScaled (455398336588740899/250000000000000000:ℚ) (24171626783464,24204054857637)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34419316810419,34621536047437), powerIntervalFromScaled (185303788121/102789888000:ℚ) (34675324898955,34880273212188)⟩,⟨powerIntervalFromScaled (1312735060278466353/1000000000000000000:ℚ) (14925228619079,14934310665918), powerIntervalFromScaled (1376849842125464861/1000000000000000000:ℚ) (16010286973922,16021737146232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (34274812700093,34475495529039), powerIntervalFromScaled (739927783807/411159552000:ℚ) (34548371938472,34751965782497)⟩,⟨powerIntervalFromScaled (1298284649245866353/1000000000000000000:ℚ) (14684065072784,14692636798162), powerIntervalFromScaled (1364019099156364861/1000000000000000000:ℚ) (15791195270243,15802158003831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (38903485765917,39154769359858), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39215225036165,39470015152341)⟩,⟨powerIntervalFromScaled (1761151955828266353/1000000000000000000:ℚ) (23000576950516,23029696667646), powerIntervalFromScaled (1835824036140764861/1000000000000000000:ℚ) (24450044900065,24483272416194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (185303788121/102789888000:ℚ) (34675324898955,34880273212188), powerIntervalFromScaled (92976720029/51394944000:ℚ) (34932331190350,35140028327285)⟩,⟨powerIntervalFromScaled (1320791451098939583/1000000000000000000:ℚ) (15060227648577,15069597960090), powerIntervalFromScaled (277073859622809513/200000000000000000:ℚ) (16156294677947,16168072228931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (34548371938472,34751965782497), powerIntervalFromScaled (371355150683/205579776000:ℚ) (34823075451108,35029602927149)⟩,⟨powerIntervalFromScaled (1308096155050639583/1000000000000000000:ℚ) (14847672546691,14856589826930), powerIntervalFromScaled (274865351620089513/200000000000000000:ℚ) (15967127595305,15978481382943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39215225036165,39470015152341), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39528273459553,39786596775704)⟩,⟨powerIntervalFromScaled (1774781464819939583/1000000000000000000:ℚ) (23263017980616,23292871388816), powerIntervalFromScaled (370005228591189513/200000000000000000:ℚ) (24728920625413,24762953739230)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (34932331190350,35140028327285), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35449339917945,35662594117604)⟩,⟨powerIntervalFromScaled (655461018130270211/500000000000000000:ℚ) (14894901952458,14903919497574), powerIntervalFromScaled (710003746995055947/500000000000000000:ℚ) (16754282816658,16767421947966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (34823075451108,35029602927149), powerIntervalFromScaled (187068834121/102789888000:ℚ) (35375917187770,35588379991132)⟩,⟨powerIntervalFromScaled (649998231168170211/500000000000000000:ℚ) (14712567802561,14721199529737), powerIntervalFromScaled (706293040671455947/500000000000000000:ℚ) (16625575162967,16638418450527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39528273459553,39786596775704), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40158299935038,40423769929861)⟩,⟨powerIntervalFromScaled (885258131590420211/500000000000000000:ℚ) (23180787440892,23210410474392), powerIntervalFromScaled (948062537607905947/500000000000000000:ℚ) (25641079930456,25677781214278)⟩⟩])

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35449339917945,35662594117604), powerIntervalFromScaled (31425341301/17131648000:ℚ) (35970346053769,36189236823479)⟩,⟨powerIntervalFromScaled (41450321852449729/31250000000000000:ℚ) (15154611678867,15164184624650), powerIntervalFromScaled (1436947374893407459/1000000000000000000:ℚ) (17049255592233,17063078399443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (35375917187770,35588379991132), powerIntervalFromScaled (376920185801/205579776000:ℚ) (35933341671661,36151830905952)⟩,⟨powerIntervalFromScaled (20610437910326427/15625000000000000:ℚ) (15031315879626,15040624299995), powerIntervalFromScaled (1433206783140707459/1000000000000000000:ℚ) (16983979106791,16997649944569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40158299935038,40423769929861), powerIntervalFromScaled (66712788633/34263296000:ℚ) (40793569512891,41066293632030)⟩,⟨powerIntervalFromScaled (28082910952932677/15625000000000000:ℚ) (23698827484571,23729909198711), powerIntervalFromScaled (1924653055748507459/1000000000000000000:ℚ) (26210841812341,26249234914164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (35970346053769,36189236823479), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (670827302688337231/500000000000000000:ℚ) (15411631464486,15421760729488), powerIntervalFromScaled (1453644065268910241/1000000000000000000:ℚ) (17341603376311,17356111442888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (35933341671661,36151830905952), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (668977083582937231/500000000000000000:ℚ) (15349114621019,15359107963604), powerIntervalFromScaled (1453644065268910241/1000000000000000000:ℚ) (17341603376311,17356111442888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (40793569512891,41066293632030), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (911988475644437231/500000000000000000:ℚ) (24218189835156,24250751270487), powerIntervalFromScaled (1953065348383010241/1000000000000000000:ℚ) (26782266602979,26822375413974)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T3Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T3Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T3Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T3Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T3Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T3Pack4Fast.wy smallRowParametersB1T3Pack4Fast.wz smallRowParametersB1T3Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T4Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(5627757273129/8000000000000:ℚ),(5188493273129/8000000000000:ℚ),(10951/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (747574441/6424368000:ℚ) (104603677548,106878097123)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525219760867343423/1000000000000000000:ℚ) (3870804831860,3876381053012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (337649635377,343089543325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (104603677548,106878097123), powerIntervalFromScaled (2978362567/12848736000:ℚ) (450866924943,457506433530)⟩,⟨powerIntervalFromScaled (467372698393037463/1000000000000000000:ℚ) (3259159991610,3264706620627), powerIntervalFromScaled (175220675713247319/250000000000000000:ℚ) (5922314626653,5927022026970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (337649635377,343089543325), powerIntervalFromScaled (649651937/2141456000:ℚ) (797590099198,807160756035)⟩,⟨powerIntervalFromScaled (432407266142537463/1000000000000000000:ℚ) (2906232907354,2911685008295), powerIntervalFromScaled (169394526767522319/250000000000000000:ℚ) (5634369446545,5639274263109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006), powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651)⟩,⟨powerIntervalFromScaled (406397337880937463/1000000000000000000:ℚ) (2652280826816,2657625059951), powerIntervalFromScaled (166659637938897319/250000000000000000:ℚ) (5500804014228,5505792897899)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (450866924943,457506433530), powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927)⟩,⟨powerIntervalFromScaled (602050687600392207/1000000000000000000:ℚ) (4733623879425,4738996472028), powerIntervalFromScaled (823181704572542591/1000000000000000000:ℚ) (7506651997856,7509918003077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (797590099198,807160756035), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (561272849971292207/1000000000000000000:ℚ) (4268734754402,4274249804095), powerIntervalFromScaled (788509387147042591/1000000000000000000:ℚ) (7045311023085,7049054401125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651), powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934)⟩,⟨powerIntervalFromScaled (513546316799692207/1000000000000000000:ℚ) (3744670085376,3750253033472), powerIntervalFromScaled (762668159749542591/1000000000000000000:ℚ) (6707651717043,6711715630326)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1257874645073,1270235823711)⟩,⟨powerIntervalFromScaled (739440394750490937/1000000000000000000:ℚ) (6408729979120,6413056193880), powerIntervalFromScaled (795240112970812659/1000000000000000000:ℚ) (7134130745309,7137785685352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (649651937/1511616000:ℚ) (1669041848224,1683196554190)⟩,⟨powerIntervalFromScaled (698144321702590937/1000000000000000000:ℚ) (5888241231145,5892973119779), powerIntervalFromScaled (754667489764512659/1000000000000000000:ℚ) (6604195585026,6608352611337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934), powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979)⟩,⟨powerIntervalFromScaled (643905037523690937/1000000000000000000:ℚ) (5226561337943,5231707286629), powerIntervalFromScaled (707113905201412659/1000000000000000000:ℚ) (6000083980936,6004734378691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1257874645073,1270235823711), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1471317666378,1484678305755)⟩,⟨powerIntervalFromScaled (187813287442632683/250000000000000000:ℚ) (6560202668660,6564398547671), powerIntervalFromScaled (806440142748629217/1000000000000000000:ℚ) (7282718612897,7286221867887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1511616000:ℚ) (1669041848224,1683196554190), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984)⟩,⟨powerIntervalFromScaled (177456597261907683/250000000000000000:ℚ) (6034039265657,6038664294921), powerIntervalFromScaled (765323422433529217/1000000000000000000:ℚ) (6742100846075,6746133215828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979), powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850)⟩,⟨powerIntervalFromScaled (162158700715257683/250000000000000000:ℚ) (5283246066888,5288361302545), powerIntervalFromScaled (711247914250729217/1000000000000000000:ℚ) (6051858722649,6056470322767)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1471317666378,1484678305755), powerIntervalFromScaled (437175413/1007744000:ℚ) (1702502180242,1716779906808)⟩,⟨powerIntervalFromScaled (18973176837193281/25000000000000000:ℚ) (6659211620644,6663319434509), powerIntervalFromScaled (406756962607347671/500000000000000000:ℚ) (7377070681226,7380475226997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2112871799720,2128421843293)⟩,⟨powerIntervalFromScaled (17944071995980781/25000000000000000:ℚ) (6133742521933,6138291393886), powerIntervalFromScaled (386120172550447671/500000000000000000:ℚ) (6832106285061,6836054985480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250)⟩,⟨powerIntervalFromScaled (16229416673588281/25000000000000000:ℚ) (5289752677864,5294864328922), powerIntervalFromScaled (355599323475297671/500000000000000000:ℚ) (6051240852315,6055852919406)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1702502180242,1716779906808), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1824793858405,1839495166939)⟩,⟨powerIntervalFromScaled (775184664986127301/1000000000000000000:ℚ) (6870535099947,6874447528099), powerIntervalFromScaled (401861549770754033/500000000000000000:ℚ) (7246581887697,7250122458979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2112871799720,2128421843293), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2232486743536,2248333022575)⟩,⟨powerIntervalFromScaled (734300879422527301/1000000000000000000:ℚ) (6343183082934,6347564023548), powerIntervalFromScaled (381343068796854033/500000000000000000:ℚ) (6707884769056,6711948469844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2955793084216,2972835300320)⟩,⟨powerIntervalFromScaled (661850651648027301/1000000000000000000:ℚ) (5442671640513,5447695584678), powerIntervalFromScaled (347115461976704033/500000000000000000:ℚ) (5839657095295,5844423383748)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1824793858405,1839495166939), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1951575455486,1966674951235)⟩,⟨powerIntervalFromScaled (775854061831883953/1000000000000000000:ℚ) (6879281630785,6883185757678), powerIntervalFromScaled (402118794918960959/500000000000000000:ℚ) (7253420181272,7256953711950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2232486743536,2248333022575), powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374)⟩,⟨powerIntervalFromScaled (735350930817983953/1000000000000000000:ℚ) (6356557313097,6360927170422), powerIntervalFromScaled (381734150662410959/500000000000000000:ℚ) (6718026704880,6722081146401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2955793084216,2972835300320), powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109)⟩,⟨powerIntervalFromScaled (658925126844483953/1000000000000000000:ℚ) (5407249209783,5412294056900), powerIntervalFromScaled (345568833628410959/500000000000000000:ℚ) (5801346567249,5806139549573)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1951575455486,1966674951235), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2082864077500,2098334849078)⟩,⟨powerIntervalFromScaled (155098796579712283/200000000000000000:ℚ) (6874576291665,6878484886452), powerIntervalFromScaled (401860987495034819/500000000000000000:ℚ) (7246566943111,7250107529769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2482182435296,2498551215739)⟩,⟨powerIntervalFromScaled (147094469246492283/200000000000000000:ℚ) (6358104333611,6362472906159), powerIntervalFromScaled (381660422586384819/500000000000000000:ℚ) (6716114335998,6720170525227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3286388014286,3303683742233)⟩,⟨powerIntervalFromScaled (130991818716612283/200000000000000000:ℚ) (5359347162556,5364419717012), powerIntervalFromScaled (343500938775884819/500000000000000000:ℚ) (5750250943318,5755078930664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2082864077500,2098334849078), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2218676367128,2234490022861)⟩,⟨powerIntervalFromScaled (193526379438934451/250000000000000000:ℚ) (6856442189310,6860367957424), powerIntervalFromScaled (16043550109011429/20000000000000000:ℚ) (7226051265208,7229612915729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2482182435296,2498551215739), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176)⟩,⟨powerIntervalFromScaled (183666696781059451/250000000000000000:ℚ) (6347842525445,6352219609602), powerIntervalFromScaled (15244913393419429/20000000000000000:ℚ) (6702175605093,6706244507948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3286388014286,3303683742233), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267)⟩,⟨powerIntervalFromScaled (162488477253784451/250000000000000000:ℚ) (5299090161890,5304196647581), powerIntervalFromScaled (13636502235439429/20000000000000000:ℚ) (5686499779476,5691370476347)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2218676367128,2234490022861), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2359028529736,2375155232088)⟩,⟨powerIntervalFromScaled (38584494740237179/50000000000000000:ℚ) (6824929584959,6828885023096), powerIntervalFromScaled (49975349601056437/62500000000000000:ℚ) (7191929279164,7195525767839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2745902090191,2762693842338)⟩,⟨powerIntervalFromScaled (36646801688987179/50000000000000000:ℚ) (6325812944491,6330208216016), powerIntervalFromScaled (47515300878050187/62500000000000000:ℚ) (6676261025271,6680353448194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3635550549906,3652943623570)⟩,⟨powerIntervalFromScaled (32195552782827179/50000000000000000:ℚ) (5226633338340,5231779248604), powerIntervalFromScaled (42225567064156437/62500000000000000:ℚ) (5610252751433,5615173105627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2359028529736,2375155232088), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2503936357215,2520344855460)⟩,⟨powerIntervalFromScaled (768248487339976161/1000000000000000000:ℚ) (6780115984325,6784113235796), powerIntervalFromScaled (49750488832870589/62500000000000000:ℚ) (7144284257839,7147928980896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2745902090191,2762693842338), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063)⟩,⟨powerIntervalFromScaled (730281992679676161/1000000000000000000:ℚ) (6292079336646,6296502232784), powerIntervalFromScaled (47332529080026839/62500000000000000:ℚ) (6638443715683,6642570187901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3635550549906,3652943623570), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233)⟩,⟨powerIntervalFromScaled (636832148462676161/1000000000000000000:ℚ) (5142162803698,5147352751469), powerIntervalFromScaled (41772226206808089/62500000000000000:ℚ) (5521700147843,5526676200704)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2503936357215,2520344855460), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2807480236694,2824353075466)⟩,⟨powerIntervalFromScaled (748354804469023191/1000000000000000000:ℚ) (6522932486346,6527160931129), powerIntervalFromScaled (800689815858289277/1000000000000000000:ℚ) (7206307505633,7209889344141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548)⟩,⟨powerIntervalFromScaled (712272579060823191/1000000000000000000:ℚ) (6064713830683,6069315693511), powerIntervalFromScaled (762778835496289277/1000000000000000000:ℚ) (6709086480204,6713149085080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4194340316412,4211565440845)⟩,⟨powerIntervalFromScaled (609633567931123191/1000000000000000000:ℚ) (4821762095910,4827099655467), powerIntervalFromScaled (669370640592489277/1000000000000000000:ℚ) (5534064589822,5539032994094)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2807480236694,2824353075466), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3129426861859,3146622828134)⟩,⟨powerIntervalFromScaled (735443216418758883/1000000000000000000:ℚ) (6357733163611,6362102044461), powerIntervalFromScaled (31490513499985879/40000000000000000:ℚ) (7028900665463,7032660198269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548), powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242)⟩,⟨powerIntervalFromScaled (701661227507958883/1000000000000000000:ℚ) (5932013263873,5936713639448), powerIntervalFromScaled (30048628420457879/40000000000000000:ℚ) (6559720797426,6563917099536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4194340316412,4211565440845), powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615)⟩,⟨powerIntervalFromScaled (589378631470658883/1000000000000000000:ℚ) (4587505093615,4592930260546), powerIntervalFromScaled (25943073181113879/40000000000000000:ℚ) (5282550085546,5287665703911)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3129426861859,3146622828134), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3828977376574,3846355229069)⟩,⟨powerIntervalFromScaled (27301689941176441/40000000000000000:ℚ) (5695317577787,5700182431535), powerIntervalFromScaled (391158452400634951/500000000000000000:ℚ) (6963910738840,6967733677829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482)⟩,⟨powerIntervalFromScaled (26184929151524441/40000000000000000:ℚ) (5355296861089,5360371728629), powerIntervalFromScaled (374276002132384951/500000000000000000:ℚ) (6525466137644,6529692378787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615), powerIntervalFromScaled (3856355581/5139494400:ℚ) (5439314248497,5454960165497)⟩,⟨powerIntervalFromScaled (20867270195464441/40000000000000000:ℚ) (3832433922838,3838012859605), powerIntervalFromScaled (318110876725934951/500000000000000000:ℚ) (5134899886662,5140093523131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3828977376574,3846355229069), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4603439634031,4620316071330)⟩,⟨powerIntervalFromScaled (316340268584565363/500000000000000000:ℚ) (5092829151930,5098043848267), powerIntervalFromScaled (73106326070473667/100000000000000000:ℚ) (6302003448396,6306418246022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554)⟩,⟨powerIntervalFromScaled (306165093473365363/500000000000000000:ℚ) (4853231539446,4858555996480), powerIntervalFromScaled (70313396792683667/100000000000000000:ℚ) (5950374192804,5955061203739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/5139494400:ℚ) (5439314248497,5454960165497), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6364666894003,6378246001214)⟩,⟨powerIntervalFromScaled (228443772090365363/500000000000000000:ℚ) (3151965876467,3157490231774), powerIntervalFromScaled (57002957351243667/100000000000000000:ℚ) (4367258974102,4372749976386)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4603439634031,4620316071330), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (333673018298562769/500000000000000000:ℚ) (5509410780406,5514394393829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (323485914248062769/500000000000000000:ℚ) (5263293442344,5268419594425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6364666894003,6378246001214), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (245611655299962769/500000000000000000:ℚ) (3507241588089,3512819535262)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869)⟩,⟨powerIntervalFromScaled (413024425131/10000000000000:ℚ) (91209497897,91861620240), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632)⟩,⟨powerIntervalFromScaled (64831688273/625000000000:ℚ) (354415474494,356215366735), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10859630370217,10863875574869), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18979507433697879/40000000000000000:ℚ) (3332552906947,3338111690527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (365071076491709063/1000000000000000000:ℚ) (2264505412968,2269612340603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063), powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32321621849705879/40000000000000000:ℚ) (7304031041060,7307512160495)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734), powerIntervalFromScaled (34137785149/25697472000:ℚ) (18207814568982,18259600491431)⟩,⟨powerIntervalFromScaled (195264375017311731/1000000000000000000:ℚ) (900379073927,903672842031), powerIntervalFromScaled (438848446209942591/1000000000000000000:ℚ) (2970266393614,2975740256327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (649651937/513949440:ℚ) (16395109380893,16433570105280)⟩,⟨powerIntervalFromScaled (41588051796711731/1000000000000000000:ℚ) (92140658932,92798009188), powerIntervalFromScaled (256245407594842591/1000000000000000000:ℚ) (1343997045011,1348094337501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736), powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280)⟩,⟨powerIntervalFromScaled (526302244242911731/1000000000000000000:ℚ) (3882569274678,3888144547415), powerIntervalFromScaled (788678824794842591/1000000000000000000:ℚ) (7047542555824,7051283732611)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (34137785149/25697472000:ℚ) (18207814568982,18259600491431), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19917329557568,19982474447842)⟩,⟨powerIntervalFromScaled (274783075991292207/1000000000000000000:ℚ) (1489733058147,1494041335712), powerIntervalFromScaled (537553417319331363/1000000000000000000:ℚ) (4005524247102,4011086402861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16395109380893,16433570105280), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692)⟩,⟨powerIntervalFromScaled (93512557182392207/1000000000000000000:ℚ) (304179936730,305795593265), powerIntervalFromScaled (325146198304331363/1000000000000000000:ℚ) (1909133722406,1913934692643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312)⟩,⟨powerIntervalFromScaled (621828156831992207/1000000000000000000:ℚ) (4964595109537,4969870728592), powerIntervalFromScaled (903742941366331363/1000000000000000000:ℚ) (8614163805970,8616113061269)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19917329557568,19982474447842), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21707721662813,21787608987229)⟩,⟨powerIntervalFromScaled (8813883246916951/25000000000000000:ℚ) (2151013120125,2156032231965), powerIntervalFromScaled (158680992332672319/250000000000000000:ℚ) (5117092172447,5122294787172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373)⟩,⟨powerIntervalFromScaled (3544610505386951/25000000000000000:ℚ) (561767636953,564226242072), powerIntervalFromScaled (97639765411272319/250000000000000000:ℚ) (2501343380868,2506606227013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629)⟩,⟨powerIntervalFromScaled (17892029749089451/25000000000000000:ℚ) (6107540199780,6112109325680), powerIntervalFromScaled (254337845592672319/250000000000000000:ℚ) (10256401806245,10256796243838)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21707721662813,21787608987229), powerIntervalFromScaled (25230546241/17131648000:ℚ) (22633360842329,22721150716695)⟩,⟨powerIntervalFromScaled (19251945124561741/40000000000000000:ℚ) (3403299950859,3408868129136), powerIntervalFromScaled (634850370379067147/1000000000000000000:ℚ) (5118594233011,5123796094053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20047161271543,20113350156701)⟩,⟨powerIntervalFromScaled (9564397705693741/40000000000000000:ℚ) (1213651913292,1217540208124), powerIntervalFromScaled (374070314379667147/1000000000000000000:ℚ) (2347261186444,2352426677850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549)⟩,⟨powerIntervalFromScaled (34423048281717741/40000000000000000:ℚ) (8014636059941,8017326805937), powerIntervalFromScaled (1025725413464467147/1000000000000000000:ℚ) (10380887206980,10381476679576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (22633360842329,22721150716695), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23579354724056,23675407896103)⟩,⟨powerIntervalFromScaled (521079425978937463/1000000000000000000:ℚ) (3825913709513,3831493049979), powerIntervalFromScaled (679919434852287633/1000000000000000000:ℚ) (5663089242986,5667975352233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20047161271543,20113350156701), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937)⟩,⟨powerIntervalFromScaled (262459468900337463/1000000000000000000:ℚ) (1392311132886,1396480909464), powerIntervalFromScaled (402031429335687633/1000000000000000000:ℚ) (2610390657190,2615713642193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322)⟩,⟨powerIntervalFromScaled (908458698450537463/1000000000000000000:ℚ) (8680497433954,8682360681750), powerIntervalFromScaled (1079060806074187633/1000000000000000000:ℚ) (11184938888333,11186841655949)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23579354724056,23675407896103), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24545746807107,24650428824710)⟩,⟨powerIntervalFromScaled (560396811813474169/1000000000000000000:ℚ) (4258918057310,4264435315419), powerIntervalFromScaled (724551681646643423/1000000000000000000:ℚ) (6219443602977,6223925048480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568)⟩,⟨powerIntervalFromScaled (284862256040074169/1000000000000000000:ℚ) (1570970543686,1575386883511), powerIntervalFromScaled (429061512932443423/1000000000000000000:ℚ) (2873149429297,2878589451059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671)⟩,⟨powerIntervalFromScaled (955894612959574169/1000000000000000000:ℚ) (9356763675322,9357707256035), powerIntervalFromScaled (1131977773842743423/1000000000000000000:ℚ) (12001433839647,12004760272770)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24545746807107,24650428824710), powerIntervalFromScaled (158799345871/102789888000:ℚ) (25036605565118,25145740566163)⟩,⟨powerIntervalFromScaled (628454407049903357/1000000000000000000:ℚ) (5042767330725,5048006400290), powerIntervalFromScaled (89835868200393121/125000000000000000:ℚ) (6145385331771,6149925149553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22018450925296,22100970423853)⟩,⟨powerIntervalFromScaled (335520655184603357/1000000000000000000:ℚ) (1999593239924,2004480942426), powerIntervalFromScaled (51776241421518121/125000000000000000:ℚ) (2727774253519,2733154254932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964)⟩,⟨powerIntervalFromScaled (1032087294063503357/1000000000000000000:ℚ) (10475781859376,10476521533272), powerIntervalFromScaled (141282775385405621/125000000000000000:ℚ) (11974674998576,11977953401960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (158799345871/102789888000:ℚ) (25036605565118,25145740566163), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25532579852727,25646260991613)⟩,⟨powerIntervalFromScaled (129665952456077607/200000000000000000:ℚ) (5279584324910,5284701572539), powerIntervalFromScaled (740089864454897457/1000000000000000000:ℚ) (6417028410387,6421347624022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22018450925296,22100970423853), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153)⟩,⟨powerIntervalFromScaled (69302859659637607/200000000000000000:ℚ) (2096908737022,2101882813961), powerIntervalFromScaled (426501934108897457/1000000000000000000:ℚ) (2847922169229,2853352592144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731)⟩,⟨powerIntervalFromScaled (211207263390057607/200000000000000000:ℚ) (10835479241082,10836800027643), powerIntervalFromScaled (1155818775666697457/1000000000000000000:ℚ) (12375271029960,12379277872024)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25532579852727,25646260991613), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26033674904077,26151995915282)⟩,⟨powerIntervalFromScaled (83510802264721671/125000000000000000:ℚ) (5518422376382,5523400449825), powerIntervalFromScaled (761378098526064279/1000000000000000000:ℚ) (6690935077481,6695014200918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22834236073025,22923765055258)⟩,⟨powerIntervalFromScaled (44658453459484171/125000000000000000:ℚ) (2193523659793,2198576704235), powerIntervalFromScaled (438555012523664279/1000000000000000000:ℚ) (2967339547333,2972812461383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157)⟩,⟨powerIntervalFromScaled (134983834978096671/125000000000000000:ℚ) (11197295534540,11199219187797), powerIntervalFromScaled (1181265116613564279/1000000000000000000:ℚ) (12778312401700,12783072046544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26033674904077,26151995915282), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26539895910380,26662951104237)⟩,⟨powerIntervalFromScaled (687723575952105501/1000000000000000000:ℚ) (5759156695950,5763978631415), powerIntervalFromScaled (782550740410794967/1000000000000000000:ℚ) (6966978982327,6970798948446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22834236073025,22923765055258), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779)⟩,⟨powerIntervalFromScaled (367779692846905501/1000000000000000000:ℚ) (2289312928128,2294437885576), powerIntervalFromScaled (450368091864994967/1000000000000000000:ℚ) (3085898579131,3091406463260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151)⟩,⟨powerIntervalFromScaled (1103589551945505501/1000000000000000000:ℚ) (11561118030404,11563665832772), powerIntervalFromScaled (1206600283802194967/1000000000000000000:ℚ) (13183682514439,13189218828584)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26539895910380,26662951104237), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27051248020655,27179132279198)⟩,⟨powerIntervalFromScaled (707240454899154443/1000000000000000000:ℚ) (6001666778650,6006316000333), powerIntervalFromScaled (160721380595594139/200000000000000000:ℚ) (7245037760428,7248579920167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656)⟩,⟨powerIntervalFromScaled (378049562519354443/1000000000000000000:ℚ) (2384157118339,2389347283082), powerIntervalFromScaled (92388023844754139/200000000000000000:ℚ) (3203476558603,3209012296127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007)⟩,⟨powerIntervalFromScaled (1127192120834754443/1000000000000000000:ℚ) (11926836798476,11930029563427), powerIntervalFromScaled (246364671191774139/200000000000000000:ℚ) (13591267488251,13597603843144)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27051248020655,27179132279198), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27567736342451,27700545115324)⟩,⟨powerIntervalFromScaled (363318145554989277/500000000000000000:ℚ) (6245836110033,6250296429284), powerIntervalFromScaled (824545718573476379/1000000000000000000:ℚ) (7524992776944,7528238898157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656), powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639)⟩,⟨powerIntervalFromScaled (194038161930889277/500000000000000000:ℚ) (2477942082700,2483191093443), powerIntervalFromScaled (473270062704976379/1000000000000000000:ℚ) (3319955573108,3325512446274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007), powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052)⟩,⟨powerIntervalFromScaled (575338795787339277/500000000000000000:ℚ) (12294344548830,12298202623636), powerIntervalFromScaled (1256933431846276379/1000000000000000000:ℚ) (14000956031455,14008115306043)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27567736342451,27700545115324), powerIntervalFromScaled (111304680759/68526592000:ℚ) (27827908167613,27963215167544)⟩,⟨powerIntervalFromScaled (762177234479112009/1000000000000000000:ℚ) (6701288716601,6705358426908), powerIntervalFromScaled (81896833072298253/100000000000000000:ℚ) (7450089190493,7453416089544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24299480417548,24401945975767)⟩,⟨powerIntervalFromScaled (414125979183412009/1000000000000000000:ℚ) (2726959404747,2732339037175), powerIntervalFromScaled (46284141154528253/100000000000000000:ℚ) (3212693358370,3218230999396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32129738984124,32307964813411)⟩,⟨powerIntervalFromScaled (1190312083502512009/1000000000000000000:ℚ) (12922600517257,12927634399339), powerIntervalFromScaled (125344329530968253/100000000000000000:ℚ) (13943778958438,13950822276523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (111304680759/68526592000:ℚ) (27827908167613,27963215167544), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28089365942551,28227195242986)⟩,⟨powerIntervalFromScaled (6175420157074559/8000000000000000:ℚ) (6828027409393,6831979940594), powerIntervalFromScaled (414601492372724639/500000000000000000:ℚ) (7587723553089,7590901154268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24299480417548,24401945975767), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764)⟩,⟨powerIntervalFromScaled (3352677957022559/8000000000000000:ℚ) (2775223667158,2780624521513), powerIntervalFromScaled (234096778561624639/500000000000000000:ℚ) (3267600514508,3273148667887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32129738984124,32307964813411), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272)⟩,⟨powerIntervalFromScaled (9616884810283359/8000000000000000:ℚ) (13111550820409,13116947529309), powerIntervalFromScaled (632883137987024639/500000000000000000:ℚ) (14145994438911,14153449445871)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28089365942551,28227195242986), powerIntervalFromScaled (336880469647/205579776000:ℚ) (28352110294356,28492486038571)⟩,⟨powerIntervalFromScaled (156329447406795257/200000000000000000:ℚ) (6955126185304,6958957624459), powerIntervalFromScaled (839407710146330403/1000000000000000000:ℚ) (7725759393760,7728783462449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24726933728816,24833254025444)⟩,⟨powerIntervalFromScaled (84796466859415257/200000000000000000:ℚ) (2823158922551,2828579593420), powerIntervalFromScaled (473484508833630403/1000000000000000000:ℚ) (3322173085258,3327730299966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32694934744814,32879012930087)⟩,⟨powerIntervalFromScaled (242775903717295257/200000000000000000:ℚ) (13300900596761,13306665057022), powerIntervalFromScaled (1278060399297930403/1000000000000000000:ℚ) (14348663890741,14356535925679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (336880469647/205579776000:ℚ) (28352110294356,28492486038571), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28616141847654,28759088248513)⟩,⟨powerIntervalFromScaled (39566814820175769/50000000000000000:ℚ) (7082571780079,7086278262860), powerIntervalFromScaled (424791203016510063/500000000000000000:ℚ) (7864183146127,7867049498529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24726933728816,24833254025444), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819)⟩,⟨powerIntervalFromScaled (21440931992475769/50000000000000000:ℚ) (2870752596665,2876191720940), powerIntervalFromScaled (239357072881810063/500000000000000000:ℚ) (3376398010301,3381962881604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32694934744814,32879012930087), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927)⟩,⟨powerIntervalFromScaled (61280937072465769/50000000000000000:ℚ) (13490637279379,13496774357723), powerIntervalFromScaled (645162780187210063/500000000000000000:ℚ) (14551774346827,14560068688899)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28616141847654,28759088248513), powerIntervalFromScaled (339846897017/205579776000:ℚ) (28881461224631,29027002564340)⟩,⟨powerIntervalFromScaled (800994608401435041/1000000000000000000:ℚ) (7210351121833,7213928832412), powerIntervalFromScaled (214931743138559343/250000000000000000:ℚ) (8002981431248,8005685934278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25158310081592,25268556320118)⟩,⟨powerIntervalFromScaled (433593553959535041/1000000000000000000:ℚ) (2917992371904,2923448628378), powerIntervalFromScaled (120970587033009343/250000000000000000:ℚ) (3430262477074,3435833646112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33265317706937,33455349392495)⟩,⟨powerIntervalFromScaled (1237328176880935041/1000000000000000000:ℚ) (13680748438591,13687262944101), powerIntervalFromScaled (325640413842434343/250000000000000000:ℚ) (14755312976486,14764034845077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (339846897017/205579776000:ℚ) (28881461224631,29027002564340), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29148069045048,29296229674919)⟩,⟨powerIntervalFromScaled (202655521150571963/250000000000000000:ℚ) (7338451325419,7341896496344), powerIntervalFromScaled (173968262176107163/200000000000000000:ℚ) (8142141052289,8144679623457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25158310081592,25268556320118), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795)⟩,⟨powerIntervalFromScaled (109576742574596963/250000000000000000:ℚ) (2964866180677,2970338289634), powerIntervalFromScaled (97797799453627163/200000000000000000:ℚ) (3483753914647,3489330068005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33265317706937,33455349392495), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150)⟩,⟨powerIntervalFromScaled (312251933208221963/250000000000000000:ℚ) (13871221778930,13878118463238), powerIntervalFromScaled (262953716300727163/200000000000000000:ℚ) (14959267082494,14968421637386)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29148069045048,29296229674919), powerIntervalFromScaled (114271108129/68526592000:ℚ) (29415965926263,29566770266476)⟩,⟨powerIntervalFromScaled (41010931874006903/50000000000000000:ℚ) (7466859687054,7470168599124), powerIntervalFromScaled (219981330796557749/250000000000000000:ℚ) (8281648989446,8284017596731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25593613014693,25707856790548)⟩,⟨powerIntervalFromScaled (22147939175921903/50000000000000000:ℚ) (3011362199120,3016848921907), powerIntervalFromScaled (123508493898357749/250000000000000000:ℚ) (3536859987928,3542439857201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150), powerIntervalFromScaled (73270756039/41115955200:ℚ) (33840892549659,34036979404924)⟩,⟨powerIntervalFromScaled (63032865909286903/50000000000000000:ℚ) (14062045136233,14069328693703), powerIntervalFromScaled (331736559257757749/250000000000000000:ℚ) (15163624098235,15173216439785)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (114271108129/68526592000:ℚ) (29415965926263,29566770266476), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29685152483252,29838625022618)⟩,⟨powerIntervalFromScaled (829784180391816383/1000000000000000000:ℚ) (7595563679176,7598732661313), powerIntervalFromScaled (222494728157740899/250000000000000000:ℚ) (8421492395070,8423687056797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25593613014693,25707856790548), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329)⟩,⟨powerIntervalFromScaled (447548889234816383/1000000000000000000:ℚ) (3057468841105,3062968979705), powerIntervalFromScaled (124754291650515899/250000000000000000:ℚ) (3589568592142,3595150953490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (33840892549659,34036979404924), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536)⟩,⟨powerIntervalFromScaled (1272276842731416383/1000000000000000000:ℚ) (14253206474791,14260881542712), powerIntervalFromScaled (334773630305690899/250000000000000000:ℚ) (15368371584925,15378406754238)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29685152483252,29838625022618), powerIntervalFromScaled (345779751757/205579776000:ℚ) (29955629328628,30111794624354)⟩,⟨powerIntervalFromScaled (839318627561766353/1000000000000000000:ℚ) (7724550945544,7727576374658), powerIntervalFromScaled (900001983342064861/1000000000000000000:ℚ) (8561658589012,8563675373721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26032846041319,26151159339357)⟩,⟨powerIntervalFromScaled (452077184009566353/1000000000000000000:ℚ) (3103174752582,3108687149173), powerIntervalFromScaled (503938454842364861/1000000000000000000:ℚ) (3641867847579,3647451521280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34421663918273,34623908134412)⟩,⟨powerIntervalFromScaled (1283866217157266353/1000000000000000000:ℚ) (14444693884631,14452765043400), powerIntervalFromScaled (1351213334347864861/1000000000000000000:ℚ) (15573497228954,15583980208059)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (29955629328628,30111794624354), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30227397072660,30386279750117)⟩,⟨powerIntervalFromScaled (848821894066239583/1000000000000000000:ℚ) (7853809296541,7856687597392), powerIntervalFromScaled (181998888079449513/200000000000000000:ℚ) (8702135054162,8703970080475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26032846041319,26151159339357), powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134)⟩,⟨powerIntervalFromScaled (456543565335339583/1000000000000000000:ℚ) (3148468806198,3153992342704), powerIntervalFromScaled (101759545179789513/200000000000000000:ℚ) (3693746094613,3699329944597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34421663918273,34623908134412), powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706)⟩,⟨powerIntervalFromScaled (1295425353030739583/1000000000000000000:ℚ) (14636495578883,14644967352198), powerIntervalFromScaled (272660515531229513/200000000000000000:ℚ) (15778988839305,15789924551335)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30227397072660,30386279750117), powerIntervalFromScaled (348746179127/205579776000:ℚ) (30500456323288,30662081075783)⟩,⟨powerIntervalFromScaled (858293895818731493/1000000000000000000:ℚ) (7983326704683,7986054349739), powerIntervalFromScaled (459978094904005947/500000000000000000:ℚ) (8842909432180,8844558868665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26476012649444,26598467841456)⟩,⟨powerIntervalFromScaled (460947931619831493/1000000000000000000:ℚ) (3193340096184,3198873693819), powerIntervalFromScaled (256797433187655947/500000000000000000:ℚ) (3745191888943,3750774822336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310)⟩,⟨powerIntervalFromScaled (1306954162783631493/1000000000000000000:ℚ) (14828599891228,14837476746274), powerIntervalFromScaled (687681076680355947/500000000000000000:ℚ) (15984834345063,15996227654428)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (30500456323288,30662081075783), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30774807686151,30939199274691)⟩,⟨powerIntervalFromScaled (433867274777170211/500000000000000000:ℚ) (8113091300306,8115664809601), powerIntervalFromScaled (29058973078216431/31250000000000000:ℚ) (8983969519395,8985429584424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26476012649444,26598467841456), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424)⟩,⟨powerIntervalFromScaled (232645091084970211/500000000000000000:ℚ) (3237777933491,3243320552300), powerIntervalFromScaled (2024725640141507/3906250000000000:ℚ) (3796193997068,3801774963719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875)⟩,⟨powerIntervalFromScaled (659226279848570211/500000000000000000:ℚ) (15020995273434,15030281621076), powerIntervalFromScaled (43355998894416431/31250000000000000:ℚ) (16191021793000,16202877505567)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30774807686151,30939199274691), powerIntervalFromScaled (117237535499/68526592000:ℚ) (31050451764595,31217635017668)⟩,⟨powerIntervalFromScaled (877143772816667199/1000000000000000000:ℚ) (8243091367461,8245507308444), powerIntervalFromScaled (939787194312307459/1000000000000000000:ℚ) (9125303262888,9126570224496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424), powerIntervalFromScaled (164361940061/102789888000:ℚ) (26923116302194,27049786144462)⟩,⟨powerIntervalFromScaled (469570217177167199/1000000000000000000:ℚ) (3281771841173,3287322479560), powerIntervalFromScaled (523002306991707459/1000000000000000000:ℚ) (3846741391983,3852319383983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829)⟩,⟨powerIntervalFromScaled (1329920457887267199/1000000000000000000:ℚ) (15213670292981,15223370487952), powerIntervalFromScaled (1399391915528407459/1000000000000000000:ℚ) (16397539345250,16409862208527)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529), powerIntervalFromScaled (251/256:ℚ) (9590462755145,9592354613061)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (31050451764595,31217635017668), powerIntervalFromScaled (704908426679/411159552000:ℚ) (31188758760085,31357347177132)⟩,⟨powerIntervalFromScaled (895634939099224091/1000000000000000000:ℚ) (8500496841074,8502591673553), powerIntervalFromScaled (233913021590261539/250000000000000000:ℚ) (9066183979852,9067532122127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (26923116302194,27049786144462), powerIntervalFromScaled (109791177353/68526592000:ℚ) (27035507782104,27163242699933)⟩,⟨powerIntervalFromScaled (482901392859124091/1000000000000000000:ℚ) (3420017618763,3425587689418), powerIntervalFromScaled (129060409660286539/250000000000000000:ℚ) (3773674346838,3779256310853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829), powerIntervalFromScaled (50132622553/27410636800:ℚ) (35747423130701,35963897725169)⟩,⟨powerIntervalFromScaled (1350471227446824091/1000000000000000000:ℚ) (15560911129279,15571366512673), powerIntervalFromScaled (349076785291186539/250000000000000000:ℚ) (16344370708906,16356572922149)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9590462755145,9592354613061), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (704908426679/411159552000:ℚ) (31188758760085,31357347177132), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31327389159698,31497388973043)⟩,⟨powerIntervalFromScaled (28136005734137229/31250000000000000:ℚ) (8566569349367,8568579838748), powerIntervalFromScaled (188108400573870699/200000000000000000:ℚ) (9136108024006,9137360086058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (27035507782104,27163242699933), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325)⟩,⟨powerIntervalFromScaled (3789274106986651/7812500000000000:ℚ) (3442230288493,3447802681871), powerIntervalFromScaled (103699624439510699/200000000000000000:ℚ) (3798011554718,3803592432019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (35747423130701,35963897725169), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391)⟩,⟨powerIntervalFromScaled (42381831892312229/31250000000000000:ℚ) (15658471781559,15669141476587), powerIntervalFromScaled (280449529600830699/200000000000000000:ℚ) (16446809562072,16459244463434)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (253/256:ℚ) (9753192104877,9754341874615)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31327389159698,31497388973043), powerIntervalFromScaled (13879899099/8061952000:ℚ) (31466343038218,31637760488555)⟩,⟨powerIntervalFromScaled (181012307422268213/200000000000000000:ℚ) (8632695191944,8634620497267), powerIntervalFromScaled (945424131197310241/1000000000000000000:ℚ) (9206092794242,9207247880988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325), powerIntervalFromScaled (330672835933/205579776000:ℚ) (27261029796766,27390908602973)⟩,⟨powerIntervalFromScaled (97427436144888213/200000000000000000:ℚ) (3464325645765,3469900133889), powerIntervalFromScaled (520738942639110241/1000000000000000000:ℚ) (3822229555425,3827809116545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391), powerIntervalFromScaled (150991153133/82231910400:ℚ) (36045617303653,36265325406056)⟩,⟨powerIntervalFromScaled (272391670742168213/200000000000000000:ℚ) (15756097233968,15766982309279), powerIntervalFromScaled (1408180622947410241/1000000000000000000:ℚ) (16549323054668,16561991786159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9753192104877,9754341874615), powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095)⟩ ![
    ⟨⟨powerIntervalFromScaled (13879899099/8061952000:ℚ) (31466343038218,31637760488555), powerIntervalFromScaled (354679033867/205579776000:ℚ) (31605620470288,31778461806670)⟩,⟨powerIntervalFromScaled (181952597980838789/200000000000000000:ℚ) (8698872956591,8700712242810), powerIntervalFromScaled (950298460192125587/1000000000000000000:ℚ) (9276136840566,9277194063032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (27261029796766,27390908602973), powerIntervalFromScaled (649651937/403097600:ℚ) (27374160438223,27505118069110)⟩,⟨powerIntervalFromScaled (97846333151798789/200000000000000000:ℚ) (3486302450634,3491878810219), powerIntervalFromScaled (522964086436125587/1000000000000000000:ℚ) (3846327052047,3851905072543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (36045617303653,36265325406056), powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588)⟩,⟨powerIntervalFromScaled (273538083289538789/200000000000000000:ℚ) (15853786095362,15864887612622), powerIntervalFromScaled (1414106054383925587/1000000000000000000:ℚ) (16651909752529,16664813448966)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095), powerIntervalFromScaled (255/256:ℚ) (9917368624013,9917756787435)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (31605620470288,31778461806670), powerIntervalFromScaled (710841281419/411159552000:ℚ) (31745221530412,31919493010236)⟩,⟨powerIntervalFromScaled (182891306373308497/200000000000000000:ℚ) (8765101239782,8766853677750), powerIntervalFromScaled (955164978753608433/1000000000000000000:ℚ) (9346238721604,9347197196917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27374160438223,27505118069110), powerIntervalFromScaled (331972139807/205579776000:ℚ) (27487537573408,27619578623868)⟩,⟨powerIntervalFromScaled (98262105732008497/200000000000000000:ℚ) (3508159475351,3513737487771), powerIntervalFromScaled (525173540116808433/1000000000000000000:ℚ) (3870302759762,3875879020183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588), powerIntervalFromScaled (151584438607/82231910400:ℚ) (36345114890282,36568082530275)⟩,⟨powerIntervalFromScaled (274682959668808497/200000000000000000:ℚ) (15951536981301,15962855995207), powerIntervalFromScaled (1420023930757508433/1000000000000000000:ℚ) (16754568228201,16767708017225)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9917368624013,9917756787435), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (710841281419/411159552000:ℚ) (31745221530412,31919493010236), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (459571076520487231/500000000000000000:ℚ) (8831378646565,8833043413030), powerIntervalFromScaled (960023675833378003/1000000000000000000:ℚ) (9416397004499,9417255855881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (27487537573408,27619578623868), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (246686878670287231/500000000000000000:ℚ) (3529895504236,3535474955494), powerIntervalFromScaled (527367290266178003/1000000000000000000:ℚ) (3894155405719,3899729691576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (36345114890282,36568082530275), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (689565744513987231/500000000000000000:ℚ) (16049348513986,16060886072277), powerIntervalFromScaled (1425934240565778003/1000000000000000000:ℚ) (16857297060877,16870674062960)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T4Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T4Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (1017471559/3212184000:ℚ) (874038074061,884144262012)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (504779312692743423/1000000000000000000:ℚ) (3650828070895,3656411854677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (337649635377,343089543325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (874038074061,884144262012), powerIntervalFromScaled (536919011/1284873600:ℚ) (1572615516734,1586397704236)⟩,⟨powerIntervalFromScaled (354483571322437463/1000000000000000000:ℚ) (2168375813139,2173408936810), powerIntervalFromScaled (155984815800422319/250000000000000000:ℚ) (4989457938623,4994722134021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (337649635377,343089543325), powerIntervalFromScaled (649651937/2141456000:ℚ) (797590099198,807160756035)⟩,⟨powerIntervalFromScaled (432407266142537463/1000000000000000000:ℚ) (2906232907354,2911685008295), powerIntervalFromScaled (169394526767522319/250000000000000000:ℚ) (5634369446545,5639274263109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006), powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651)⟩,⟨powerIntervalFromScaled (406397337880937463/1000000000000000000:ℚ) (2652280826816,2657625059951), powerIntervalFromScaled (166659637938897319/250000000000000000:ℚ) (5500804014228,5505792897899)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1572615516734,1586397704236), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (458768890457892207/1000000000000000000:ℚ) (3171114701022,3176643435633), powerIntervalFromScaled (711006845393442591/1000000000000000000:ℚ) (6048835626685,6053449510683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (797590099198,807160756035), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (561272849971292207/1000000000000000000:ℚ) (4268734754402,4274249804095), powerIntervalFromScaled (788509387147042591/1000000000000000000:ℚ) (7045311023085,7049054401125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651), powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934)⟩,⟨powerIntervalFromScaled (513546316799692207/1000000000000000000:ℚ) (3744670085376,3750253033472), powerIntervalFromScaled (762668159749542591/1000000000000000000:ℚ) (6707651717043,6711715630326)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3032118688214,3049234259221)⟩,⟨powerIntervalFromScaled (561540551199490937/1000000000000000000:ℚ) (4271736006734,4277250374413), powerIntervalFromScaled (683253147522829217/1000000000000000000:ℚ) (5704063012385,5708922050523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984)⟩,⟨powerIntervalFromScaled (676569385823190937/1000000000000000000:ℚ) (5622010490674,5626923289314), powerIntervalFromScaled (785453355221829217/1000000000000000000:ℚ) (7005101418188,7008884276387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934), powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850)⟩,⟨powerIntervalFromScaled (615377799636590937/1000000000000000000:ℚ) (4888876202054,4894185444634), powerIntervalFromScaled (737899770658729217/1000000000000000000:ℚ) (6389058869024,6393401614592)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3032118688214,3049234259221), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3324542855009,3341857421598)⟩,⟨powerIntervalFromScaled (14910483050218281/25000000000000000:ℚ) (4668507975190,4673904854354), powerIntervalFromScaled (328716911515547671/500000000000000000:ℚ) (5389221053814,5394276404514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1884053467516,1898945912984), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2112871799720,2128421843293)⟩,⟨powerIntervalFromScaled (17944071995980781/25000000000000000:ℚ) (6133742521933,6138291393886), powerIntervalFromScaled (386120172550447671/500000000000000000:ℚ) (6832106285061,6836054985480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250)⟩,⟨powerIntervalFromScaled (16229416673588281/25000000000000000:ℚ) (5289752677864,5294864328922), powerIntervalFromScaled (355599323475297671/500000000000000000:ℚ) (6051240852315,6055852919406)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3324542855009,3341857421598), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3476097130339,3493466346951)⟩,⟨powerIntervalFromScaled (609787546984927301/1000000000000000000:ℚ) (4823557253081,4828894073567), powerIntervalFromScaled (320759516032404033/500000000000000000:ℚ) (5198040529510,5203201579609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2112871799720,2128421843293), powerIntervalFromScaled (8445475181/17131648000:ℚ) (2232486743536,2248333022575)⟩,⟨powerIntervalFromScaled (734300879422527301/1000000000000000000:ℚ) (6343183082934,6347564023548), powerIntervalFromScaled (381343068796854033/500000000000000000:ℚ) (6707884769056,6711948469844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2955793084216,2972835300320)⟩,⟨powerIntervalFromScaled (661850651648027301/1000000000000000000:ℚ) (5442671640513,5447695584678), powerIntervalFromScaled (347115461976704033/500000000000000000:ℚ) (5839657095295,5844423383748)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3476097130339,3493466346951), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3631224931944,3648617800468)⟩,⟨powerIntervalFromScaled (607659776908583953/1000000000000000000:ℚ) (4798769791932,4804116727748), powerIntervalFromScaled (319553631322260959/500000000000000000:ℚ) (5169262801295,5174438848397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/17131648000:ℚ) (2232486743536,2248333022575), powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374)⟩,⟨powerIntervalFromScaled (735350930817983953/1000000000000000000:ℚ) (6356557313097,6360927170422), powerIntervalFromScaled (381734150662410959/500000000000000000:ℚ) (6718026704880,6722081146401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2955793084216,2972835300320), powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109)⟩,⟨powerIntervalFromScaled (658925126844483953/1000000000000000000:ℚ) (5407249209783,5412294056900), powerIntervalFromScaled (345568833628410959/500000000000000000:ℚ) (5801346567249,5806139549573)⟩⟩])))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3631224931944,3648617800468), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3789935102605,3807319816895)⟩,⟨powerIntervalFromScaled (120919097223372283/200000000000000000:ℚ) (4763144568506,4768505702113), powerIntervalFromScaled (317878513672134819/500000000000000000:ℚ) (5129372456265,5134568889578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2355586753659,2371706261374), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2482182435296,2498551215739)⟩,⟨powerIntervalFromScaled (147094469246492283/200000000000000000:ℚ) (6358104333611,6362472906159), powerIntervalFromScaled (381660422586384819/500000000000000000:ℚ) (6716114335998,6720170525227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3286388014286,3303683742233)⟩,⟨powerIntervalFromScaled (130991818716612283/200000000000000000:ℚ) (5359347162556,5364419717012), powerIntervalFromScaled (343500938775884819/500000000000000000:ℚ) (5750250943318,5755078930664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1142250791098,1154000478484), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3789935102605,3807319816895), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3952236327859,3969580286496)⟩,⟨powerIntervalFromScaled (150149122848059451/250000000000000000:ℚ) (4716781134253,4722160139732), powerIntervalFromScaled (12629408058801429/20000000000000000:ℚ) (5078477920850,5083699680864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2482182435296,2498551215739), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176)⟩,⟨powerIntervalFromScaled (183666696781059451/250000000000000000:ℚ) (6347842525445,6352219609602), powerIntervalFromScaled (15244913393419429/20000000000000000:ℚ) (6702175605093,6706244507948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3286388014286,3303683742233), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267)⟩,⟨powerIntervalFromScaled (162488477253784451/250000000000000000:ℚ) (5299090161890,5304196647581), powerIntervalFromScaled (13636502235439429/20000000000000000:ℚ) (5686499779476,5691370476347)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3952236327859,3969580286496), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4118137141862,4135406960464)⟩,⟨powerIntervalFromScaled (29783236098357179/50000000000000000:ℚ) (4659804535934,4665204557347), powerIntervalFromScaled (39140599846487687/62500000000000000:ℚ) (5016712831117,5021964288017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2612284162809,2628877329176), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2745902090191,2762693842338)⟩,⟨powerIntervalFromScaled (36646801688987179/50000000000000000:ℚ) (6325812944491,6330208216016), powerIntervalFromScaled (47515300878050187/62500000000000000:ℚ) (6676261025271,6680353448194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3635550549906,3652943623570)⟩,⟨powerIntervalFromScaled (32195552782827179/50000000000000000:ℚ) (5226633338340,5231779248604), powerIntervalFromScaled (42225567064156437/62500000000000000:ℚ) (5610252751433,5615173105627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (941896883632,952451712031), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4118137141862,4135406960464), powerIntervalFromScaled (574496653/856582400:ℚ) (4287645932911,4304807456022)⟩,⟨powerIntervalFromScaled (589802227283776161/1000000000000000000:ℚ) (4592365646982,4597789177295), powerIntervalFromScaled (38756060007083089/62500000000000000:ℚ) (4944236362050,4949521194758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2745902090191,2762693842338), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063)⟩,⟨powerIntervalFromScaled (730281992679676161/1000000000000000000:ℚ) (6292079336646,6296502232784), powerIntervalFromScaled (47332529080026839/62500000000000000:ℚ) (6638443715683,6642570187901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3635550549906,3652943623570), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233)⟩,⟨powerIntervalFromScaled (636832148462676161/1000000000000000000:ℚ) (5142162803698,5147352751469), powerIntervalFromScaled (41772226206808089/62500000000000000:ℚ) (5521700147843,5526676200704)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4287645932911,4304807456022), powerIntervalFromScaled (35119451117/51394944000:ℚ) (4460770948672,4477789261253)⟩,⟨powerIntervalFromScaled (583011185890323191/1000000000000000000:ℚ) (4514641604836,4520090365413), powerIntervalFromScaled (613014991414584173/1000000000000000000:ℚ) (4861233656803,4866554732684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2883046160835,2900009802063), powerIntervalFromScaled (1948955811/3426329600:ℚ) (3023726116647,3040834069810)⟩,⟨powerIntervalFromScaled (726706705034623191/1000000000000000000:ℚ) (6246728223216,6251187825405), powerIntervalFromScaled (753474968622184173/1000000000000000000:ℚ) (6588819505819,6592990162272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233), powerIntervalFromScaled (889928211/1370531840:ℚ) (4003387151133,4020711689229)⟩,⟨powerIntervalFromScaled (628718943092723191/1000000000000000000:ℚ) (5045896299687,5051133867870), powerIntervalFromScaled (660066773718384173/1000000000000000000:ℚ) (5421063489912,5426100226867)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (761826524083,771134889434), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (35119451117/51394944000:ℚ) (4460770948672,4477789261253), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4637520301122,4654359739656)⟩,⟨powerIntervalFromScaled (287646957843908627/500000000000000000:ℚ) (4426836362215,4432311182912), powerIntervalFromScaled (605006356712589277/1000000000000000000:ℚ) (4767916363554,4773275618813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (3023726116647,3040834069810), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548)⟩,⟨powerIntervalFromScaled (361106178349308627/500000000000000000:ℚ) (6189869058486,6194373975648), powerIntervalFromScaled (748710839915089277/1000000000000000000:ℚ) (6527507110919,6531731575844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1370531840:ℚ) (4003387151133,4020711689229), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4194340316412,4211565440845)⟩,⟨powerIntervalFromScaled (309786672784458627/500000000000000000:ℚ) (4938083993624,4943371585695), powerIntervalFromScaled (650744736466489277/1000000000000000000:ℚ) (5308596288478,5313697489891)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4637520301122,4654359739656), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778)⟩,⟨powerIntervalFromScaled (548275941954358883/1000000000000000000:ℚ) (4123843004071,4129387130464), powerIntervalFromScaled (24170353242273879/40000000000000000:ℚ) (4759235847898,4764598514717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3167951506576,3185175329548), powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242)⟩,⟨powerIntervalFromScaled (701661227507958883/1000000000000000000:ℚ) (5932013263873,5936713639448), powerIntervalFromScaled (30048628420457879/40000000000000000:ℚ) (6559720797426,6563917099536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4194340316412,4211565440845), powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615)⟩,⟨powerIntervalFromScaled (589378631470658883/1000000000000000000:ℚ) (4587505093615,4592930260546), powerIntervalFromScaled (25943073181113879/40000000000000000:ℚ) (5282550085546,5287665703911)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5774565790972,5789542449014)⟩,⟨powerIntervalFromScaled (19528941061396441/40000000000000000:ℚ) (3475718769419,3481294254052), powerIntervalFromScaled (297533604823484951/500000000000000000:ℚ) (4652916627659,4658319118382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3467075867224,3484442717242), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482)⟩,⟨powerIntervalFromScaled (26184929151524441/40000000000000000:ℚ) (5355296861089,5360371728629), powerIntervalFromScaled (374276002132384951/500000000000000000:ℚ) (6525466137644,6529692378787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615), powerIntervalFromScaled (3856355581/5139494400:ℚ) (5439314248497,5454960165497)⟩,⟨powerIntervalFromScaled (20867270195464441/40000000000000000:ℚ) (3832433922838,3838012859605), powerIntervalFromScaled (318110876725934951/500000000000000000:ℚ) (5134899886662,5140093523131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (287582660242,292437245146), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5774565790972,5789542449014), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6606048657703,6618980467606)⟩,⟨powerIntervalFromScaled (216407048770765363/500000000000000000:ℚ) (2910264035741,2915717569311), powerIntervalFromScaled (53650441926493667/100000000000000000:ℚ) (3994008571802,3999572201765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4108270304353,4125545426482), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554)⟩,⟨powerIntervalFromScaled (306165093473365363/500000000000000000:ℚ) (4853231539446,4858555996480), powerIntervalFromScaled (70313396792683667/100000000000000000:ℚ) (5950374192804,5955061203739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/5139494400:ℚ) (5439314248497,5454960165497), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6364666894003,6378246001214)⟩,⟨powerIntervalFromScaled (228443772090365363/500000000000000000:ℚ) (3151965876467,3157490231774), powerIntervalFromScaled (57002957351243667/100000000000000000:ℚ) (4367258974102,4372749976386)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6606048657703,6618980467606), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (233542567114962769/500000000000000000:ℚ) (3256204758763,3261750846231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4807181715041,4823819573554), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (323485914248062769/500000000000000000:ℚ) (5263293442344,5268419594425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6364666894003,6378246001214), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (245611655299962769/500000000000000000:ℚ) (3507241588089,3512819535262)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632)⟩,⟨powerIntervalFromScaled (64831688273/625000000000:ℚ) (354415474494,356215366735), powerIntervalFromScaled (22007337685471559/40000000000000000:ℚ) (4145007266336,4150547620618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25489511608265879/40000000000000000:ℚ) (5146991245025,5152178731915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10238449463867,10239592987632), powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (365071076491709063/1000000000000000000:ℚ) (2264505412968,2269612340603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063), powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32321621849705879/40000000000000000:ℚ) (7304031041060,7307512160495)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (1041916289/755808000:ℚ) (19686977013582,19750279574331)⟩,⟨powerIntervalFromScaled (356823000785311731/1000000000000000000:ℚ) (2189501177039,2194551064619), powerIntervalFromScaled (587916354499942591/1000000000000000000:ℚ) (4570738909610,4576169661984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15042035875710,15071168863746), powerIntervalFromScaled (649651937/513949440:ℚ) (16395109380893,16433570105280)⟩,⟨powerIntervalFromScaled (41588051796711731/1000000000000000000:ℚ) (92140658932,92798009188), powerIntervalFromScaled (256245407594842591/1000000000000000000:ℚ) (1343997045011,1348094337501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736), powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280)⟩,⟨powerIntervalFromScaled (526302244242911731/1000000000000000000:ℚ) (3882569274678,3888144547415), powerIntervalFromScaled (788678824794842591/1000000000000000000:ℚ) (7047542555824,7051283732611)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19686977013582,19750279574331), powerIntervalFromScaled (122414859/85658240:ℚ) (21241595219017,21317573966194)⟩,⟨powerIntervalFromScaled (422699320451292207/1000000000000000000:ℚ) (2810575895278,2815991484706), powerIntervalFromScaled (671063369154531363/1000000000000000000:ℚ) (5554704265930,5559659809347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16395109380893,16433570105280), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692)⟩,⟨powerIntervalFromScaled (93512557182392207/1000000000000000000:ℚ) (304179936730,305795593265), powerIntervalFromScaled (325146198304331363/1000000000000000000:ℚ) (1909133722406,1913934692643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312)⟩,⟨powerIntervalFromScaled (621828156831992207/1000000000000000000:ℚ) (4964595109537,4969870728592), powerIntervalFromScaled (903742941366331363/1000000000000000000:ℚ) (8614163805970,8616113061269)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21241595219017,21317573966194), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22042241554637,22124963450134)⟩,⟨powerIntervalFromScaled (266401368030249629/500000000000000000:ℚ) (3953457591018,3959026010382), powerIntervalFromScaled (167114853905297319/250000000000000000:ℚ) (5522964130324,5527939403215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17809620460956,17858402257692), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18539998477475,18594322376178)⟩,⟨powerIntervalFromScaled (94802630127199629/500000000000000000:ℚ) (862182846316,865393780344), powerIntervalFromScaled (78848827056397319/250000000000000000:ℚ) (1825348772800,1830063610186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24514323006560,24618721541936)⟩,⟨powerIntervalFromScaled (381751015001249629/500000000000000000:ℚ) (6718464159000,6722518200617), powerIntervalFromScaled (229458806200347319/250000000000000000:ℚ) (8812876202334,8814565519810)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22042241554637,22124963450134), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22858486284247,22948225789315)⟩,⟨powerIntervalFromScaled (14126163239589451/25000000000000000:ℚ) (4311104773755,4316609899930), powerIntervalFromScaled (141082942517701449/200000000000000000:ℚ) (5978844640739,5983510758763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18539998477475,18594322376178), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373)⟩,⟨powerIntervalFromScaled (5370555546684451/25000000000000000:ℚ) (1036403960354,1039973384824), powerIntervalFromScaled (69037624938861449/200000000000000000:ℚ) (2085090780967,2090054740866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24514323006560,24618721541936), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629)⟩,⟨powerIntervalFromScaled (20306366869396951/25000000000000000:ℚ) (7360245892314,7363668174464), powerIntervalFromScaled (194396089083981449/200000000000000000:ℚ) (9589766105238,9590375391443)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22858486284247,22948225789315), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23690359006081,23787393843678)⟩,⟨powerIntervalFromScaled (23855003610297741/40000000000000000:ℚ) (4667997669000,4673394733082), powerIntervalFromScaled (741474683077367147/1000000000000000000:ℚ) (6434734097890,6439038319454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19285834808096,19345959910373), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20047161271543,20113350156701)⟩,⟨powerIntervalFromScaled (9564397705693741/40000000000000000:ℚ) (1213651913292,1217540208124), powerIntervalFromScaled (374070314379667147/1000000000000000000:ℚ) (2347261186444,2352426677850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549)⟩,⟨powerIntervalFromScaled (34423048281717741/40000000000000000:ℚ) (8014636059941,8017326805937), powerIntervalFromScaled (1025725413464467147/1000000000000000000:ℚ) (10380887206980,10381476679576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23690359006081,23787393843678), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24537888871636,24642499982724)⟩,⟨powerIntervalFromScaled (626779242354137463/1000000000000000000:ℚ) (5022967746708,5028216248446), powerIntervalFromScaled (776628643514387633/1000000000000000000:ℚ) (6889407001247,6893301497192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20047161271543,20113350156701), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937)⟩,⟨powerIntervalFromScaled (262459468900337463/1000000000000000000:ℚ) (1392311132886,1396480909464), powerIntervalFromScaled (402031429335687633/1000000000000000000:ℚ) (2610390657190,2615713642193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322)⟩,⟨powerIntervalFromScaled (908458698450537463/1000000000000000000:ℚ) (8680497433954,8682360681750), powerIntervalFromScaled (1079060806074187633/1000000000000000000:ℚ) (11184938888333,11186841655949)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24537888871636,24642499982724), powerIntervalFromScaled (26431927611/17131648000:ℚ) (24967534224476,25076039819169)⟩,⟨powerIntervalFromScaled (34210215033453327/50000000000000000:ℚ) (5715770784556,5720622005356), powerIntervalFromScaled (767112781092543423/1000000000000000000:ℚ) (6765347798297,6769358731043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20824009166322,20896527840937), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21218263293380,21294047672824)⟩,⟨powerIntervalFromScaled (15640816506883327/50000000000000000:ℚ) (1803391789743,1808083099873), powerIntervalFromScaled (388913566458043423/1000000000000000000:ℚ) (2485825692844,2491079401869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28055631215078,28193134417718)⟩,⟨powerIntervalFromScaled (49192434352858327/50000000000000000:ℚ) (9762854091969,9763209482023), powerIntervalFromScaled (1078822240947443423/1000000000000000000:ℚ) (11181299815542,11183196436226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (24967534224476,25076039819169), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25401104599752,25513576100897)⟩,⟨powerIntervalFromScaled (699214761855474169/1000000000000000000:ℚ) (5901553081642,5906275438613), powerIntervalFromScaled (391742499057786743/500000000000000000:ℚ) (6979242058810,6983050122599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21218263293380,21294047672824), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568)⟩,⟨powerIntervalFromScaled (324287668745874169/1000000000000000000:ℚ) (1901708338601,1906501904500), powerIntervalFromScaled (200840050891336743/500000000000000000:ℚ) (2607029059877,2612350295764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28055631215078,28193134417718), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671)⟩,⟨powerIntervalFromScaled (1008024460915674169/1000000000000000000:ℚ) (10118319028662,10118499818125), powerIntervalFromScaled (552298181346486743/500000000000000000:ℚ) (11576643768341,11579218597152)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25401104599752,25513576100897), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25838603521916,25955112742889)⟩,⟨powerIntervalFromScaled (713990186314403357/1000000000000000000:ℚ) (6086282029662,6090867462619), powerIntervalFromScaled (99953020409468121/125000000000000000:ℚ) (7192175459768,7195771697973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21616409288454,21695527137568), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22018450925296,22100970423853)⟩,⟨powerIntervalFromScaled (335520655184603357/1000000000000000000:ℚ) (1999593239924,2004480942426), powerIntervalFromScaled (51776241421518121/125000000000000000:ℚ) (2727774253519,2733154254932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964)⟩,⟨powerIntervalFromScaled (1032087294063503357/1000000000000000000:ℚ) (10475781859376,10476521533272), powerIntervalFromScaled (141282775385405621/125000000000000000:ℚ) (11974674998576,11977953401960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25838603521916,25955112742889), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26280034490022,26400653632230)⟩,⟨powerIntervalFromScaled (145705911592037607/200000000000000000:ℚ) (6269837213120,6274278173595), powerIntervalFromScaled (815529128516597457/1000000000000000000:ℚ) (7404021409197,7407397422916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22018450925296,22100970423853), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153)⟩,⟨powerIntervalFromScaled (69302859659637607/200000000000000000:ℚ) (2096908737022,2101882813961), powerIntervalFromScaled (426501934108897457/1000000000000000000:ℚ) (2847922169229,2853352592144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731)⟩,⟨powerIntervalFromScaled (211207263390057607/200000000000000000:ℚ) (10835479241082,10836800027643), powerIntervalFromScaled (1155818775666697457/1000000000000000000:ℚ) (12375271029960,12379277872024)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26280034490022,26400653632230), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26725400978111,26850202628526)⟩,⟨powerIntervalFromScaled (92853985230909171/125000000000000000:ℚ) (6452101863174,6456391307068), powerIntervalFromScaled (831198769850464279/1000000000000000000:ℚ) (7614656872284,7617804813059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22424391948308,22510381688153), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22834236073025,22923765055258)⟩,⟨powerIntervalFromScaled (44658453459484171/125000000000000000:ℚ) (2193523659793,2198576704235), powerIntervalFromScaled (438555012523664279/1000000000000000000:ℚ) (2967339547333,2972812461383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157)⟩,⟨powerIntervalFromScaled (134983834978096671/125000000000000000:ℚ) (11197295534540,11199219187797), powerIntervalFromScaled (1181265116613564279/1000000000000000000:ℚ) (12778312401700,12783072046544)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26725400978111,26850202628526), powerIntervalFromScaled (54812811033/34263296000:ℚ) (26949561121040,27076481365498)⟩,⟨powerIntervalFromScaled (386105692780113331/500000000000000000:ℚ) (6831728653860,6835677709096), powerIntervalFromScaled (823903766536894967/1000000000000000000:ℚ) (7516359181005,7519614670709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22834236073025,22923765055258), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23040622951850,23131947557819)⟩,⟨powerIntervalFromScaled (191547447525813331/500000000000000000:ℚ) (2431203037378,2436423407787), powerIntervalFromScaled (429450385768994967/1000000000000000000:ℚ) (2876988423397,2882429876340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30465227599680,30626497923808)⟩,⟨powerIntervalFromScaled (559452377075113331/500000000000000000:ℚ) (11798009495647,11800973093261), powerIntervalFromScaled (1178905422367894967/1000000000000000000:ℚ) (12740763619306,12745452303557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (26949561121040,27076481365498), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27174706435587,27303763564320)⟩,⟨powerIntervalFromScaled (779312197648405501/1000000000000000000:ℚ) (6924523562171,6928384481792), powerIntervalFromScaled (16628619678916021/20000000000000000:ℚ) (7617792617054,7620937095191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23040622951850,23131947557819), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779)⟩,⟨powerIntervalFromScaled (388418380729405501/1000000000000000000:ℚ) (2481161971978,2486412906223), powerIntervalFromScaled (8703341787834021/20000000000000000:ℚ) (2933614092873,2939075758559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30465227599680,30626497923808), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151)⟩,⟨powerIntervalFromScaled (1130878845512405501/1000000000000000000:ℚ) (11984290956194,11987586608903), powerIntervalFromScaled (23827985626578021/20000000000000000:ℚ) (12939974921220,12945041991426)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27174706435587,27303763564320), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27400837349138,27532049699898)⟩,⟨powerIntervalFromScaled (393176653985359207/500000000000000000:ℚ) (7016934818201,7020706093897), powerIntervalFromScaled (167779729009594139/200000000000000000:ℚ) (7718854499102,7721886337205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23247986986582,23341124618779), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23456328633753,23551296745049)⟩,⟨powerIntervalFromScaled (196840681535109207/500000000000000000:ℚ) (2530873157813,2536152988882), powerIntervalFromScaled (88164669912614139/200000000000000000:ℚ) (2989989128477,2995469269938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31014890177820,31181712610334)⟩,⟨powerIntervalFromScaled (571411960692809207/500000000000000000:ℚ) (12171050358582,12174683341674), powerIntervalFromScaled (240772987218314139/200000000000000000:ℚ) (13139721042149,13145172200614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27400837349138,27532049699898), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27627954287584,27761340245493)⟩,⟨powerIntervalFromScaled (793334598774954443/1000000000000000000:ℚ) (7108948981941,7112629166612), powerIntervalFromScaled (846306618517358263/1000000000000000000:ℚ) (7819530776990,7822448411566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23456328633753,23551296745049), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656)⟩,⟨powerIntervalFromScaled (398883727236454443/1000000000000000000:ℚ) (2580322318171,2585629423505), powerIntervalFromScaled (446419038133658263/1000000000000000000:ℚ) (3046098834887,3051595763727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31014890177820,31181712610334), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007)⟩,⟨powerIntervalFromScaled (1154739881643154443/1000000000000000000:ℚ) (12358274241966,12362249771824), powerIntervalFromScaled (1216302274868758263/1000000000000000000:ℚ) (13339988127825,13345829015909)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27627954287584,27761340245493), powerIntervalFromScaled (167037040847/102789888000:ℚ) (27856057675336,27991635672742)⟩,⟨powerIntervalFromScaled (160051190692940761/200000000000000000:ℚ) (7200552806091,7204140513361), powerIntervalFromScaled (853654774315276379/1000000000000000000:ℚ) (7919807592084,7922609524131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23665648348173,23762464441656), powerIntervalFromScaled (155266812943/102789888000:ℚ) (23875946582948,23974628211754)⟩,⟨powerIntervalFromScaled (80805071904720761/200000000000000000:ℚ) (2629495481737,2634828282915), powerIntervalFromScaled (451954028216476379/1000000000000000000:ℚ) (3101928808978,3107440885026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31569725711298,31742199800342)⟩,⟨powerIntervalFromScaled (233325325447300761/200000000000000000:ℚ) (12545949303519,12550272537800), powerIntervalFromScaled (1228711187075276379/1000000000000000000:ℚ) (13540762480632,13546998678911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (27856057675336,27991635672742), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28085147935330,28222936451658)⟩,⟨powerIntervalFromScaled (403558628289039277/500000000000000000:ℚ) (7291733232355,7295227136080), powerIntervalFromScaled (215235745916509457/250000000000000000:ℚ) (8019671273660,8022356068184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (23875946582948,23974628211754), powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639)⟩,⟨powerIntervalFromScaled (204553073669639277/500000000000000000:ℚ) (2678378973259,2683735935654), powerIntervalFromScaled (114357048541034457/250000000000000000:ℚ) (3157464931360,3162990562308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31569725711298,31742199800342), powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052)⟩,⟨powerIntervalFromScaled (589242030087139277/500000000000000000:ℚ) (12734062394630,12738738432443), powerIntervalFromScaled (310272890826359457/250000000000000000:ℚ) (13742030555922,13748667584351)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28085147935330,28222936451658), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28315225489041,28455243050652)⟩,⟨powerIntervalFromScaled (813918393767012009/1000000000000000000:ℚ) (7382477387881,7385876221654), powerIntervalFromScaled (86817111903378253/100000000000000000:ℚ) (8119108335448,8121674620977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24087223789494,24187788556639), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24299480417548,24401945975767)⟩,⟨powerIntervalFromScaled (414125979183412009/1000000000000000000:ℚ) (2726959404747,2732339037175), powerIntervalFromScaled (46284141154528253/100000000000000000:ℚ) (3212693358370,3218230999396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32129738984124,32307964813411)⟩,⟨powerIntervalFromScaled (1190312083502512009/1000000000000000000:ℚ) (12922600517257,12927634399339), powerIntervalFromScaled (125344329530968253/100000000000000000:ℚ) (13943778958438,13950822276523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28315225489041,28455243050652), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28546290756493,28688555936539)⟩,⟨powerIntervalFromScaled (6565274014216959/8000000000000000:ℚ) (7472772581839,7476075138496), powerIntervalFromScaled (437669527050374639/500000000000000000:ℚ) (8218105472308,8220551940402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24299480417548,24401945975767), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764)⟩,⟨powerIntervalFromScaled (3352677957022559/8000000000000000:ℚ) (2775223667158,2780624521513), powerIntervalFromScaled (234096778561624639/500000000000000000:ℚ) (3267600514508,3273148667887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32129738984124,32307964813411), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272)⟩,⟨powerIntervalFromScaled (9616884810283359/8000000000000000:ℚ) (13111550820409,13116947529309), powerIntervalFromScaled (632883137987024639/500000000000000000:ℚ) (14145994438911,14153449445871)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28546290756493,28688555936539), powerIntervalFromScaled (33927129719/20557977600:ℚ) (28778344156271,28922875574554)⟩,⟨powerIntervalFromScaled (165467943685635257/200000000000000000:ℚ) (7562606302132,7565811433253), powerIntervalFromScaled (882446663744630403/1000000000000000000:ℚ) (8316649557023,8318974961783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24512716915182,24617100966764), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24726933728816,24833254025444)⟩,⟨powerIntervalFromScaled (84796466859415257/200000000000000000:ℚ) (2823158922551,2828579593420), powerIntervalFromScaled (473484508833630403/1000000000000000000:ℚ) (3322173085258,3327730299966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32694934744814,32879012930087)⟩,⟨powerIntervalFromScaled (242775903717295257/200000000000000000:ℚ) (13300900596761,13306665057022), powerIntervalFromScaled (1278060399297930403/1000000000000000000:ℚ) (14348663890741,14356535925679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (28778344156271,28922875574554), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29011386105530,29158202428357)⟩,⟨powerIntervalFromScaled (41697984129750769/50000000000000000:ℚ) (7651966212232,7655072827642), powerIntervalFromScaled (444746912008710063/500000000000000000:ℚ) (8414727637208,8416930794784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24726933728816,24833254025444), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819)⟩,⟨powerIntervalFromScaled (21440931992475769/50000000000000000:ℚ) (2870752596665,2876191720940), powerIntervalFromScaled (239357072881810063/500000000000000000:ℚ) (3376398010301,3381962881604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32694934744814,32879012930087), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927)⟩,⟨powerIntervalFromScaled (61280937072465769/50000000000000000:ℚ) (13490637279379,13496774357723), powerIntervalFromScaled (645162780187210063/500000000000000000:ℚ) (14551774346827,14560068688899)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29011386105530,29158202428357), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29245417020004,29394536960050)⟩,⟨powerIntervalFromScaled (840519034189035041/1000000000000000000:ℚ) (7740840148134,7743847215401), powerIntervalFromScaled (224120103031309343/250000000000000000:ℚ) (8512326932359,8514406720450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24942131303235,25050405645819), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25158310081592,25268556320118)⟩,⟨powerIntervalFromScaled (433593553959535041/1000000000000000000:ℚ) (2917992371904,2923448628378), powerIntervalFromScaled (120970587033009343/250000000000000000:ℚ) (3430262477074,3435833646112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33265317706937,33455349392495)⟩,⟨powerIntervalFromScaled (1237328176880935041/1000000000000000000:ℚ) (13680748438591,13687262944101), powerIntervalFromScaled (325640413842434343/250000000000000000:ℚ) (14755312976486,14764034845077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29245417020004,29394536960050), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29480437314020,29631879630187)⟩,⟨powerIntervalFromScaled (211754416034896963/250000000000000000:ℚ) (7829216115419,7832122659347), powerIntervalFromScaled (180681261281467163/200000000000000000:ℚ) (8609434830973,8611390188336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25158310081592,25268556320118), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795)⟩,⟨powerIntervalFromScaled (109576742574596963/250000000000000000:ℚ) (2964866180677,2970338289634), powerIntervalFromScaled (97797799453627163/200000000000000000:ℚ) (3483753914647,3489330068005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33265317706937,33455349392495), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150)⟩,⟨powerIntervalFromScaled (312251933208221963/250000000000000000:ℚ) (13871221778930,13878118463238), powerIntervalFromScaled (262953716300727163/200000000000000000:ℚ) (14959267082494,14968421637386)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29480437314020,29631879630187), powerIntervalFromScaled (57411418781/34263296000:ℚ) (29716447400503,29870230897782)⟩,⟨powerIntervalFromScaled (42672773218866903/50000000000000000:ℚ) (7917082286443,7919887388571), powerIntervalFromScaled (227567846579207749/250000000000000000:ℚ) (8706038887804,8707868813747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25375470505431,25487706538795), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25593613014693,25707856790548)⟩,⟨powerIntervalFromScaled (22147939175921903/50000000000000000:ℚ) (3011362199120,3016848921907), powerIntervalFromScaled (123508493898357749/250000000000000000:ℚ) (3536859987928,3542439857201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150), powerIntervalFromScaled (73270756039/41115955200:ℚ) (33840892549659,34036979404924)⟩,⟨powerIntervalFromScaled (63032865909286903/50000000000000000:ℚ) (14062045136233,14069328693703), powerIntervalFromScaled (331736559257757749/250000000000000000:ℚ) (15163624098235,15173216439785)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (29716447400503,29870230897782), powerIntervalFromScaled (4322097707/2569747200:ℚ) (29953447690992,30109591220324)⟩,⟨powerIntervalFromScaled (859832327815816383/1000000000000000000:ℚ) (8004426997602,8007129795694), powerIntervalFromScaled (229268883100390899/250000000000000000:ℚ) (8802126821202,8803830375087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25593613014693,25707856790548), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329)⟩,⟨powerIntervalFromScaled (447548889234816383/1000000000000000000:ℚ) (3057468841105,3062968979705), powerIntervalFromScaled (124754291650515899/250000000000000000:ℚ) (3589568592142,3595150953490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (33840892549659,34036979404924), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536)⟩,⟨powerIntervalFromScaled (1272276842731416383/1000000000000000000:ℚ) (14253206474791,14260881542712), powerIntervalFromScaled (334773630305690899/250000000000000000:ℚ) (15368371584925,15378406754238)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (241/256:ℚ) (8798474988431,8803789156791)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (29953447690992,30109591220324), powerIntervalFromScaled (115472489499/68526592000:ℚ) (30072319290967,30229649919750)⟩,⟨powerIntervalFromScaled (874860269677035721/1000000000000000000:ℚ) (8211480912085,8213935454607), powerIntervalFromScaled (911787512881664861/1000000000000000000:ℚ) (8727420203640,8729222147832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25812738047730,25929007562329), powerIntervalFromScaled (322877012689/205579776000:ℚ) (25922669147218,26039958294928)⟩,⟨powerIntervalFromScaled (460789305350835721/1000000000000000000:ℚ) (3191720484402,3197253735605), powerIntervalFromScaled (492818350399464861/1000000000000000000:ℚ) (3524040069442,3529619153125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536), powerIntervalFromScaled (147431440289/82231910400:ℚ) (34275983649036,34476678916128)⟩,⟨powerIntervalFromScaled (1292578338498535721/1000000000000000000:ℚ) (14589179595090,14597552182471), powerIntervalFromScaled (1336490412519464861/1000000000000000000:ℚ) (15324407791547,15334347523996)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8798474988431,8803789156791), powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863)⟩ ![
    ⟨⟨powerIntervalFromScaled (115472489499/68526592000:ℚ) (30072319290967,30229649919750), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30191438595646,30349961053785)⟩,⟨powerIntervalFromScaled (878035308333266353/1000000000000000000:ℚ) (8255443458465,8257844265587), powerIntervalFromScaled (915110879408124561/1000000000000000000:ℚ) (8774347240104,8776087492931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322877012689/205579776000:ℚ) (25922669147218,26039958294928), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26032846041319,26151159339357)⟩,⟨powerIntervalFromScaled (463070293958366353/1000000000000000000:ℚ) (3215035312089,3220573430391), powerIntervalFromScaled (495230707965324561/1000000000000000000:ℚ) (3549495275782,3555075850363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (34275983649036,34476678916128), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34421663918273,34623908134412)⟩,⟨powerIntervalFromScaled (1298401744140166353/1000000000000000000:ℚ) (14686014209526,14694590035400), powerIntervalFromScaled (1342505587470824561/1000000000000000000:ℚ) (15426019847839,15436180450379)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863), powerIntervalFromScaled (243/256:ℚ) (8953989351555,8958657028948)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30191438595646,30349961053785), powerIntervalFromScaled (347716772371/205579776000:ℚ) (30310805656084,30470524679190)⟩,⟨powerIntervalFromScaled (220298766266790747/250000000000000000:ℚ) (8299269270178,8301616156034), powerIntervalFromScaled (183683786660909513/200000000000000000:ℚ) (8821138338322,8822816699980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26032846041319,26151159339357), powerIntervalFromScaled (324176316563/205579776000:ℚ) (26143268784385,26262610756000)⟩,⟨powerIntervalFromScaled (116333952408615747/250000000000000000:ℚ) (3238245924524,3243788633392), powerIntervalFromScaled (99525508197109513/200000000000000000:ℚ) (3574844935014,3580426719132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34421663918273,34623908134412), powerIntervalFromScaled (148024725763/82231910400:ℚ) (34567669258784,34771468843336)⟩,⟨powerIntervalFromScaled (326054399332465747/250000000000000000:ℚ) (14782927919294,14791708122788), powerIntervalFromScaled (269702669943829513/200000000000000000:ℚ) (15527721268930,15538103956090)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8953989351555,8958657028948), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (347716772371/205579776000:ℚ) (30310805656084,30470524679190), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30430420523252,30591340852632)⟩,⟨powerIntervalFromScaled (884339526811839583/1000000000000000000:ℚ) (8342956941954,8345249727576), powerIntervalFromScaled (184342332015538841/200000000000000000:ℚ) (8867792029657,8869408307599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324176316563/205579776000:ℚ) (26143268784385,26262610756000), powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134)⟩,⟨powerIntervalFromScaled (467585839641939583/1000000000000000000:ℚ) (3261350952915,3266897980803), powerIntervalFromScaled (100001767065578841/200000000000000000:ℚ) (3600087622685,3605670340303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (34567669258784,34771468843336), powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706)⟩,⟨powerIntervalFromScaled (1310025887081839583/1000000000000000000:ℚ) (14879919262417,14888904975559), powerIntervalFromScaled (270902737417018841/200000000000000000:ℚ) (15629510549840,15640116528848)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (245/256:ℚ) (9110943897553,9114946233153)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30430420523252,30591340852632), powerIntervalFromScaled (69803215249/41115955200:ℚ) (30550283248038,30712409630688)⟩,⟨powerIntervalFromScaled (887468680558769343/1000000000000000000:ℚ) (8386505078171,8388743591460), powerIntervalFromScaled (462494522649255947/500000000000000000:ℚ) (8914306855152,8915860864051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26253937430671,26374312605134), powerIntervalFromScaled (108491873479/68526592000:ℚ) (26364852034336,26486264946931)⟩,⟨powerIntervalFromScaled (469820371300669343/1000000000000000000:ℚ) (3284349041970,3289900122293), powerIntervalFromScaled (251187288461405947/500000000000000000:ℚ) (3625221927691,3630805308064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706), powerIntervalFromScaled (49539337079/27410636800:ℚ) (34860655440458,35067585052189)⟩,⟨powerIntervalFromScaled (1315826602464469343/1000000000000000000:ℚ) (14976986784333,14986179132061), powerIntervalFromScaled (680253293724305947/500000000000000000:ℚ) (15731386192996,15742216663787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9110943897553,9114946233153), powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803)⟩ ![
    ⟨⟨powerIntervalFromScaled (69803215249/41115955200:ℚ) (30550283248038,30712409630688), powerIntervalFromScaled (10284286123/6046464000:ℚ) (30670393881241,30833731069838)⟩,⟨powerIntervalFromScaled (890582513356531493/1000000000000000000:ℚ) (8429912292773,8432096368466), powerIntervalFromScaled (928251074600645743/1000000000000000000:ℚ) (8960681365445,8962172927164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108491873479/68526592000:ℚ) (26364852034336,26486264946931), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26476012649444,26598467841456)⟩,⟨powerIntervalFromScaled (472039391986331493/1000000000000000000:ℚ) (3307238849747,3312793720850), powerIntervalFromScaled (504724751762445743/1000000000000000000:ℚ) (3650246452130,3655830229780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (34860655440458,35067585052189), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310)⟩,⟨powerIntervalFromScaled (1321619732598531493/1000000000000000000:ℚ) (15074129037803,15083529137975), powerIntervalFromScaled (1366492038747845743/1000000000000000000:ℚ) (15833346708144,15844402863374)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803), powerIntervalFromScaled (247/256:ℚ) (9269340043718,9272658051534)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (30670393881241,30833731069838), powerIntervalFromScaled (116771793373/68526592000:ℚ) (30790752473581,30955305226473)⟩,⟨powerIntervalFromScaled (446840506155331177/500000000000000000:ℚ) (8473177209206,8475306688843), powerIntervalFromScaled (29109304177535181/31250000000000000:ℚ) (9006914120715,9008343064276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26476012649444,26598467841456), powerIntervalFromScaled (326774924311/205579776000:ℚ) (26587419329960,26710921348668)⟩,⟨powerIntervalFromScaled (237121444565481177/500000000000000000:ℚ) (3330019047522,3335577452649), powerIntervalFromScaled (3961401139848639/7812500000000000:ℚ) (3675159811173,3680743725854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310), powerIntervalFromScaled (149211296711/82231910400:ℚ) (35154942766439,35365028179456)⟩,⟨powerIntervalFromScaled (663702633329081177/500000000000000000:ℚ) (15171344582853,15180953546263), powerIntervalFromScaled (2680605525350441/1953125000000000:ℚ) (15935390612291,15946673637347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9269340043718,9272658051534), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (116771793373/68526592000:ℚ) (30790752473581,30955305226473), powerIntervalFromScaled (43870629007/25697472000:ℚ) (30911359075692,31077132156890)⟩,⟨powerIntervalFromScaled (448382082291820211/500000000000000000:ℚ) (8516298460352,8518373192246), powerIntervalFromScaled (467364504149482429/500000000000000000:ℚ) (9053003690604,9054369852155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326774924311/205579776000:ℚ) (26587419329960,26710921348668), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424)⟩,⟨powerIntervalFromScaled (238215425110770211/500000000000000000:ℚ) (3352688319639,3358250006906), powerIntervalFromScaled (254689172726182429/500000000000000000:ℚ) (3699960632927,3705544429601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (35154942766439,35365028179456), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875)⟩,⟨powerIntervalFromScaled (666591596934720211/500000000000000000:ℚ) (15268631986692,15278450917080), powerIntervalFromScaled (689220273098732429/500000000000000000:ℚ) (16037516429627,16049027502639)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (249/256:ℚ) (9429179197197,9431793756934)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (30911359075692,31077132156890), powerIntervalFromScaled (351614683993/205579776000:ℚ) (31032213738123,31199211917295)⟩,⟨powerIntervalFromScaled (449915978696754877/500000000000000000:ℚ) (8559274688450,8561294527652), powerIntervalFromScaled (937944884275007459/1000000000000000000:ℚ) (9098948654152,9100251876935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26699072129756,26823625528424), powerIntervalFromScaled (65614845637/41115955200:ℚ) (26810971102607,26936580440474)⟩,⟨powerIntervalFromScaled (239301631399954877/500000000000000000:ℚ) (3375245363379,3380810085745), powerIntervalFromScaled (511681736592907459/1000000000000000000:ℚ) (3724647558303,3730230987105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875), powerIntervalFromScaled (29960916437/16446382080:ℚ) (35450531807074,35663798859676)⟩,⟨powerIntervalFromScaled (669476751755004877/500000000000000000:ℚ) (15365989823638,15376019817700), powerIntervalFromScaled (1384403578513107459/1000000000000000000:ℚ) (16139722691451,16151462983300)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9429179197197,9431793756934), powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529)⟩ ![
    ⟨⟨powerIntervalFromScaled (351614683993/205579776000:ℚ) (31032213738123,31199211917295), powerIntervalFromScaled (11742144531/6852659200:ℚ) (31153316511341,31321544563802)⟩,⟨powerIntervalFromScaled (902884378013867199/1000000000000000000:ℚ) (8602104545036,8604069353305), powerIntervalFromScaled (941145347491491507/1000000000000000000:ℚ) (9144747599734,9145987734052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65614845637/41115955200:ℚ) (26810971102607,26936580440474), powerIntervalFromScaled (164361940061/102789888000:ℚ) (26923116302194,27049786144462)⟩,⟨powerIntervalFromScaled (480760114462267199/1000000000000000000:ℚ) (3397688888831,3403256404066), powerIntervalFromScaled (513969505557491507/1000000000000000000:ℚ) (3749219240891,3754802057102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (35450531807074,35663798859676), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829)⟩,⟨powerIntervalFromScaled (1344716184908967199/1000000000000000000:ℚ) (15463416675052,15473658822455), powerIntervalFromScaled (1390359114094191507/1000000000000000000:ℚ) (16242007936105,16253978610439)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529), powerIntervalFromScaled (251/256:ℚ) (9590462755145,9592354613061)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (31153316511341,31321544563802), powerIntervalFromScaled (352913987867/205579776000:ℚ) (31274667445733,31444130152435)⟩,⟨powerIntervalFromScaled (905921413773824091/1000000000000000000:ℚ) (8644786690882,8646696336650), powerIntervalFromScaled (236082595972836539/250000000000000000:ℚ) (9190399124989,9191576028178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (26923116302194,27049786144462), powerIntervalFromScaled (109791177353/68526592000:ℚ) (27035507782104,27163242699933)⟩,⟨powerIntervalFromScaled (482901392859124091/1000000000000000000:ℚ) (3420017618763,3425587689418), powerIntervalFromScaled (129060409660286539/250000000000000000:ℚ) (3773674346838,3779256310853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829), powerIntervalFromScaled (50132622553/27410636800:ℚ) (35747423130701,35963897725169)⟩,⟨powerIntervalFromScaled (1350471227446824091/1000000000000000000:ℚ) (15560911129279,15571366512673), powerIntervalFromScaled (349076785291186539/250000000000000000:ℚ) (16344370708906,16356572922149)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9590462755145,9592354613061), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (352913987867/205579776000:ℚ) (31274667445733,31444130152435), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31396266591598,31566968739125)⟩,⟨powerIntervalFromScaled (28404470376787229/31250000000000000:ℚ) (8687319795925,8689174154269), powerIntervalFromScaled (189499995895510699/200000000000000000:ℚ) (9235901836758,9237015373152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (27035507782104,27163242699933), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325)⟩,⟨powerIntervalFromScaled (3789274106986651/7812500000000000:ℚ) (3442230288493,3447802681871), powerIntervalFromScaled (103699624439510699/200000000000000000:ℚ) (3798011554718,3803592432019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (35747423130701,35963897725169), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391)⟩,⟨powerIntervalFromScaled (42381831892312229/31250000000000000:ℚ) (15658471781559,15669141476587), powerIntervalFromScaled (280449529600830699/200000000000000000:ℚ) (16446809562072,16459244463434)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (253/256:ℚ) (9753192104877,9754341874615)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31396266591598,31566968739125), powerIntervalFromScaled (118071097247/68526592000:ℚ) (31518113999156,31690060379715)⟩,⟨powerIntervalFromScaled (182389856060268213/200000000000000000:ℚ) (8729702539197,8731501491804), powerIntervalFromScaled (950654120313310241/1000000000000000000:ℚ) (9281254351029,9282304391926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27148145595829,27276950166325), powerIntervalFromScaled (330672835933/205579776000:ℚ) (27261029796766,27390908602973)⟩,⟨powerIntervalFromScaled (97427436144888213/200000000000000000:ℚ) (3464325645765,3469900133889), powerIntervalFromScaled (520738942639110241/1000000000000000000:ℚ) (3822229555425,3827809116545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391), powerIntervalFromScaled (150991153133/82231910400:ℚ) (36045617303653,36265325406056)⟩,⟨powerIntervalFromScaled (272391670742168213/200000000000000000:ℚ) (15756097233968,15766982309279), powerIntervalFromScaled (1408180622947410241/1000000000000000000:ℚ) (16549323054668,16561991786159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9753192104877,9754341874615), powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095)⟩ ![
    ⟨⟨powerIntervalFromScaled (118071097247/68526592000:ℚ) (31518113999156,31690060379715), powerIntervalFromScaled (177431471839/102789888000:ℚ) (31640209718545,31813405129956)⟩,⟨powerIntervalFromScaled (182988017199598789/200000000000000000:ℚ) (8771933608777,8773677043910), powerIntervalFromScaled (953792792520725587/1000000000000000000:ℚ) (9326455292862,9327441716495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (27261029796766,27390908602973), powerIntervalFromScaled (649651937/403097600:ℚ) (27374160438223,27505118069110)⟩,⟨powerIntervalFromScaled (97846333151798789/200000000000000000:ℚ) (3486302450634,3491878810219), powerIntervalFromScaled (522964086436125587/1000000000000000000:ℚ) (3846327052047,3851905072543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (36045617303653,36265325406056), powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588)⟩,⟨powerIntervalFromScaled (273538083289538789/200000000000000000:ℚ) (15853786095362,15864887612622), powerIntervalFromScaled (1414106054383925587/1000000000000000000:ℚ) (16651909752529,16664813448966)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095), powerIntervalFromScaled (255/256:ℚ) (9917368624013,9917756787435)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (31640209718545,31813405129956), powerIntervalFromScaled (71102519123/41115955200:ℚ) (31762553799821,31937003045509)⟩,⟨powerIntervalFromScaled (183583091338448497/200000000000000000:ℚ) (8814011701724,8815699514193), powerIntervalFromScaled (956915982280908433/1000000000000000000:ℚ) (9371503296338,9372425987844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27374160438223,27505118069110), powerIntervalFromScaled (331972139807/205579776000:ℚ) (27487537573408,27619578623868)⟩,⟨powerIntervalFromScaled (98262105732008497/200000000000000000:ℚ) (3508159475351,3513737487771), powerIntervalFromScaled (525173540116808433/1000000000000000000:ℚ) (3870302759762,3875879020183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588), powerIntervalFromScaled (151584438607/82231910400:ℚ) (36345114890282,36568082530275)⟩,⟨powerIntervalFromScaled (274682959668808497/200000000000000000:ℚ) (15951536981301,15962855995207), powerIntervalFromScaled (1420023930757508433/1000000000000000000:ℚ) (16754568228201,16767708017225)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9917368624013,9917756787435), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (71102519123/41115955200:ℚ) (31762553799821,31937003045509), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (460437689990937231/500000000000000000:ℚ) (8855935524012,8857567615139), powerIntervalFromScaled (960023675833378003/1000000000000000000:ℚ) (9416397004499,9417255855881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (27487537573408,27619578623868), powerIntervalFromScaled (649651937/401523000:ℚ) (27601161255443,27734290326275)⟩,⟨powerIntervalFromScaled (246686878670287231/500000000000000000:ℚ) (3529895504236,3535474955494), powerIntervalFromScaled (527367290266178003/1000000000000000000:ℚ) (3894155405719,3899729691576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (36345114890282,36568082530275), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (689565744513987231/500000000000000000:ℚ) (16049348513986,16060886072277), powerIntervalFromScaled (1425934240565778003/1000000000000000000:ℚ) (16857297060877,16870674062960)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T4Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T4Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T4Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T4Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T4Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T4Pack4Fast.wy smallRowParametersB1T4Pack4Fast.wz smallRowParametersB1T4Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T5Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(6131363273129/8000000000000:ℚ),(4400299273129/8000000000000:ℚ),(5179/62500:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (12240313/401523000:ℚ) (6112995036,6330138648)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (559486661446843423/1000000000000000000:ℚ) (4248726806562,4254246321047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (747574441/6424368000:ℚ) (104603677548,106878097123)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525219760867343423/1000000000000000000:ℚ) (3870804831860,3876381053012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (6112995036,6330138648), powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168)⟩,⟨powerIntervalFromScaled (439737637529237463/1000000000000000000:ℚ) (2979141271432,2984617983978), powerIntervalFromScaled (867657097563242591/1000000000000000000:ℚ) (8112023965166,8114598755146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (104603677548,106878097123), powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927)⟩,⟨powerIntervalFromScaled (405792410253337463/1000000000000000000:ℚ) (2646463857810,2651805200770), powerIntervalFromScaled (857808029312042591/1000000000000000000:ℚ) (7976666547070,7979402017362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006), powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934)⟩,⟨powerIntervalFromScaled (317288039452637463/1000000000000000000:ℚ) (1841517432555,1846249338263), powerIntervalFromScaled (823563878214642591/1000000000000000000:ℚ) (7511789322494,7515049764965)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (724828426290,733857042168), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1112039451527,1123620432175)⟩,⟨powerIntervalFromScaled (754101933904090937/1000000000000000000:ℚ) (6596902007822,6601065506303), powerIntervalFromScaled (859744764626929217/1000000000000000000:ℚ) (8003225548158,8005929763299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1062016288278,1073309314927), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1471317666378,1484678305755)⟩,⟨powerIntervalFromScaled (717996146546090937/1000000000000000000:ℚ) (6136680906821,6141227496862), powerIntervalFromScaled (826025978428129217/1000000000000000000:ℚ) (7544912894559,7548137342816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934), powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850)⟩,⟨powerIntervalFromScaled (615377799636590937/1000000000000000000:ℚ) (4888876202054,4894185444634), powerIntervalFromScaled (737899770658729217/1000000000000000000:ℚ) (6389058869024,6393401614592)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1112039451527,1123620432175), powerIntervalFromScaled (497627963/1284873600:ℚ) (1338610002160,1351367972929)⟩,⟨powerIntervalFromScaled (19886706671890781/25000000000000000:ℚ) (7137147765030,7140799671478), powerIntervalFromScaled (424720873349897671/500000000000000000:ℚ) (7862264134714,7865132698969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1471317666378,1484678305755), powerIntervalFromScaled (437175413/1007744000:ℚ) (1702502180242,1716779906808)⟩,⟨powerIntervalFromScaled (18973176837193281/25000000000000000:ℚ) (6659211620644,6663319434509), powerIntervalFromScaled (406756962607347671/500000000000000000:ℚ) (7377070681226,7380475226997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250)⟩,⟨powerIntervalFromScaled (16229416673588281/25000000000000000:ℚ) (5289752677864,5294864328922), powerIntervalFromScaled (355599323475297671/500000000000000000:ℚ) (6051240852315,6055852919406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1338610002160,1351367972929), powerIntervalFromScaled (674132563/1606092000:ℚ) (1587474507532,1601315881962)⟩,⟨powerIntervalFromScaled (799002593483827301/1000000000000000000:ℚ) (7183936693497,7187541307095), powerIntervalFromScaled (426427987731210959/500000000000000000:ℚ) (7908886868953,7911701495444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1702502180242,1716779906808), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1951575455486,1966674951235)⟩,⟨powerIntervalFromScaled (762466686556527301/1000000000000000000:ℚ) (6705040139632,6709106433306), powerIntervalFromScaled (408233378827110959/500000000000000000:ℚ) (7416571749404,7419934425640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250), powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109)⟩,⟨powerIntervalFromScaled (645537751569127301/1000000000000000000:ℚ) (5246106669808,5251242133164), powerIntervalFromScaled (353487291033060959/500000000000000000:ℚ) (5998341576989,6002993268678)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1587474507532,1601315881962), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1858849389983,1873661636142)⟩,⟨powerIntervalFromScaled (159592260838432283/200000000000000000:ℚ) (7170141446786,7173760052342), powerIntervalFromScaled (17034329248947429/20000000000000000:ℚ) (7893316484635,7896149170907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1951575455486,1966674951235), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2218676367128,2234490022861)⟩,⟨powerIntervalFromScaled (152375693104052283/200000000000000000:ℚ) (6697417250882,6701490483816), powerIntervalFromScaled (16306127353039429/20000000000000000:ℚ) (7401040718555,7404419895176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267)⟩,⟨powerIntervalFromScaled (127545371355932283/200000000000000000:ℚ) (5152814647234,5157999157012), powerIntervalFromScaled (13971725404273429/20000000000000000:ℚ) (5893736072122,5898464031816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1858849389983,1873661636142), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2152936797095,2168589544021)⟩,⟨powerIntervalFromScaled (39617323180572179/50000000000000000:ℚ) (7095901849826,7099595061077), powerIntervalFromScaled (52876608456326839/62500000000000000:ℚ) (7815705855552,7818627865027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2218676367128,2234490022861), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2503936357215,2520344855460)⟩,⟨powerIntervalFromScaled (37858546623377179/50000000000000000:ℚ) (6636511833222,6640640036086), powerIntervalFromScaled (50627689849170589/62500000000000000:ℚ) (7330726223483,7334179483826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233)⟩,⟨powerIntervalFromScaled (31287729679512179/50000000000000000:ℚ) (5010869277693,5016123484722), powerIntervalFromScaled (42877907312270589/62500000000000000:ℚ) (5738468619844,5743304581708)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2152936797095,2168589544021), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2469926475268,2486272482787)⟩,⟨powerIntervalFromScaled (782162863736923191/1000000000000000000:ℚ) (6961889746533,6965714642576), powerIntervalFromScaled (835789771870289277/1000000000000000000:ℚ) (7676729248379,7679808282978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2503936357215,2520344855460), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2807480236694,2824353075466)⟩,⟨powerIntervalFromScaled (748354804469023191/1000000000000000000:ℚ) (6522932486346,6527160931129), powerIntervalFromScaled (800689815858289277/1000000000000000000:ℚ) (7206307505633,7209889344141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4194340316412,4211565440845)⟩,⟨powerIntervalFromScaled (609633567931123191/1000000000000000000:ℚ) (4821762095910,4827099655467), powerIntervalFromScaled (669370640592489277/1000000000000000000:ℚ) (5534064589822,5539032994094)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (679322760867,687994934493), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2469926475268,2486272482787), powerIntervalFromScaled (882523/1606092:ℚ) (2809997290784,2826873307367)⟩,⟨powerIntervalFromScaled (767418168495458883/1000000000000000000:ℚ) (6769317893549,6773325153188), powerIntervalFromScaled (32840728545689879/40000000000000000:ℚ) (7477590840955,7480888213514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2807480236694,2824353075466), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3129426861859,3146622828134)⟩,⟨powerIntervalFromScaled (735443216418758883/1000000000000000000:ℚ) (6357733163611,6362102044461), powerIntervalFromScaled (31490513499985879/40000000000000000:ℚ) (7028900665463,7032660198269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4194340316412,4211565440845), powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615)⟩,⟨powerIntervalFromScaled (589378631470658883/1000000000000000000:ℚ) (4587505093615,4592930260546), powerIntervalFromScaled (25943073181113879/40000000000000000:ℚ) (5282550085546,5287665703911)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2809997290784,2826873307367), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4404353097021,4421421618246)⟩,⟨powerIntervalFromScaled (25001424384468441/40000000000000000:ℚ) (5002385527203,5007643708517), powerIntervalFromScaled (83296126928373667/100000000000000000:ℚ) (7638467478408,7641589077462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3129426861859,3146622828134), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4603439634031,4620316071330)⟩,⟨powerIntervalFromScaled (24205846572132441/40000000000000000:ℚ) (4769540420137,4774899034458), powerIntervalFromScaled (80101831217623667/100000000000000000:ℚ) (7210665625210,7214243014584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6364666894003,6378246001214)⟩,⟨powerIntervalFromScaled (17174126852596441/40000000000000000:ℚ) (2876028557428,2881469653261), powerIntervalFromScaled (65492316082683667/100000000000000000:ℚ) (5358913790871,5363986593043)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (121744465570,124302575588), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4404353097021,4421421618246), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (343627345149062769/500000000000000000:ℚ) (5753370146330,5758196016407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4603439634031,4620316071330), powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403)⟩,⟨powerIntervalFromScaled (118574965003304207/250000000000000000:ℚ) (3330608690501,3336167183956), powerIntervalFromScaled (333673018298562769/500000000000000000:ℚ) (5509410780406,5514394393829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6364666894003,6378246001214), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (67067142774079207/250000000000000000:ℚ) (1437969896045,1442205830603), powerIntervalFromScaled (245611655299962769/500000000000000000:ℚ) (3507241588089,3512819535262)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (750897236451509063/1000000000000000000:ℚ) (6555622258578,6559822157170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6380187864269,6393726628403), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (750897236451509063/1000000000000000000:ℚ) (6555622258578,6559822157170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (542324803171/625000000000:ℚ) (8112886455297,8115460210400)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22149382616956,22233017525797)⟩,⟨powerIntervalFromScaled (273440155652692207/1000000000000000000:ℚ) (1479014336891,1483307861678), powerIntervalFromScaled (836190149646542591/1000000000000000000:ℚ) (7682150210358,7685223190986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16578799107916,16618568246734), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19917329557568,19982474447842)⟩,⟨powerIntervalFromScaled (111881529884692207/1000000000000000000:ℚ) (396216896383,398161740970), powerIntervalFromScaled (611135841851042591/1000000000000000000:ℚ) (4839285456026,4844615757899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312)⟩,⟨powerIntervalFromScaled (442919399110292207/1000000000000000000:ℚ) (3010967566679,3016454170039), powerIntervalFromScaled (977325365898042591/1000000000000000000:ℚ) (9667593891479,9668089595455)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22149382616956,22233017525797), powerIntervalFromScaled (978180511/642436800:ℚ) (24280741018430,24383038404471)⟩,⟨powerIntervalFromScaled (14394015895386951/25000000000000000:ℚ) (4432130821622,4437604145247), powerIntervalFromScaled (223566727763722319/250000000000000000:ℚ) (8481366225151,8483485333342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19917329557568,19982474447842), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21707721662813,21787608987229)⟩,⟨powerIntervalFromScaled (8813883246916951/25000000000000000:ℚ) (2151013120125,2156032231965), powerIntervalFromScaled (158680992332672319/250000000000000000:ℚ) (5117092172447,5122294787172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629)⟩,⟨powerIntervalFromScaled (17892029749089451/25000000000000000:ℚ) (6107540199780,6112109325680), powerIntervalFromScaled (254337845592672319/250000000000000000:ℚ) (10256401806245,10256796243838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24280741018430,24383038404471), powerIntervalFromScaled (79676453/50190375:ℚ) (26515337159464,26638161606451)⟩,⟨powerIntervalFromScaled (685817443589037463/1000000000000000000:ℚ) (5735644645868,5740482513611), powerIntervalFromScaled (1026551459354667147/1000000000000000000:ℚ) (10393192975261,10393801851471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21707721662813,21787608987229), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23579354724056,23675407896103)⟩,⟨powerIntervalFromScaled (428515508027337463/1000000000000000000:ℚ) (2867761993348,2873199993541), powerIntervalFromScaled (730276088319867147/1000000000000000000:ℚ) (6292004355251,6296427312487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322)⟩,⟨powerIntervalFromScaled (807793086956237463/1000000000000000000:ℚ) (7300734339551,7304218889179), powerIntervalFromScaled (1129417459541767147/1000000000000000000:ℚ) (11961506035697,11964760835361)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26515337159464,26638161606451), powerIntervalFromScaled (10406976421/6424368000:ℚ) (27671498513460,27805302231233)⟩,⟨powerIntervalFromScaled (853995055354274169/1000000000000000000:ℚ) (7924461192175,7927257707859), powerIntervalFromScaled (1040039022298943423/1000000000000000000:ℚ) (10594779308643,10595709181168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23579354724056,23675407896103), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24545746807107,24650428824710)⟩,⟨powerIntervalFromScaled (560396811813474169/1000000000000000000:ℚ) (4258918057310,4264435315419), powerIntervalFromScaled (724551681646643423/1000000000000000000:ℚ) (6219443602977,6223925048480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671)⟩,⟨powerIntervalFromScaled (955894612959574169/1000000000000000000:ℚ) (9356763675322,9357707256035), powerIntervalFromScaled (1131977773842743423/1000000000000000000:ℚ) (12001433839647,12004760272770)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (27671498513460,27805302231233), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28853646088083,28998914834472)⟩,⟨powerIntervalFromScaled (182363811422917607/200000000000000000:ℚ) (8727865238173,8729666599104), powerIntervalFromScaled (138000546554255621/125000000000000000:ℚ) (11567514048491,11570072980893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24545746807107,24650428824710), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25532579852727,25646260991613)⟩,⟨powerIntervalFromScaled (119848777295857607/200000000000000000:ℚ) (4701132375215,4706517257250), powerIntervalFromScaled (96092373518518121/125000000000000000:ℚ) (6786497425421,6790488750025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731)⟩,⟨powerIntervalFromScaled (200575354698577607/200000000000000000:ℚ) (10042366131954,10042430623217), powerIntervalFromScaled (148058487419993121/125000000000000000:ℚ) (12829333503033,12834189837790)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28853646088083,28998914834472), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30061836621551,30219062475639)⟩,⟨powerIntervalFromScaled (969720694352705501/1000000000000000000:ℚ) (9556922592929,9557579524529), powerIntervalFromScaled (1168084754561764279/1000000000000000000:ℚ) (12569033448842,12573399747354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25532579852727,25646260991613), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26539895910380,26662951104237)⟩,⟨powerIntervalFromScaled (637614070817105501/1000000000000000000:ℚ) (5151471496988,5156656694313), powerIntervalFromScaled (812473617421564279/1000000000000000000:ℚ) (7363170288020,7366589491507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151)⟩,⟨powerIntervalFromScaled (1049398332524105501/1000000000000000000:ℚ) (10735391888264,10736549127179), powerIntervalFromScaled (1236523160812964279/1000000000000000000:ℚ) (13667651144393,13674139518272)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30061836621551,30219062475639), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31296125869179,31465807133964)⟩,⟨powerIntervalFromScaled (513847575599789277/500000000000000000:ℚ) (10410238489293,10410874279316), powerIntervalFromScaled (246454877690914139/200000000000000000:ℚ) (13598591947911,13604942851701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26539895910380,26662951104237), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27567736342451,27700545115324)⟩,⟨powerIntervalFromScaled (337750540041239277/500000000000000000:ℚ) (5608931018176,5613852219386), powerIntervalFromScaled (171149637318114139/200000000000000000:ℚ) (7948450509413,7951219038116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151), powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052)⟩,⟨powerIntervalFromScaled (547726373009039277/500000000000000000:ℚ) (11435888111829,11438219083791), powerIntervalFromScaled (257627179972674139/200000000000000000:ℚ) (14515446616481,14523665107318)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31296125869179,31465807133964), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32556568638843,32739209747213)⟩,⟨powerIntervalFromScaled (54286892694290769/50000000000000000:ℚ) (11286944384669,11289020185497), powerIntervalFromScaled (129656778868988253/100000000000000000:ℚ) (14655496099669,14664007768311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27567736342451,27700545115324), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28616141847654,28759088248513)⟩,⟨powerIntervalFromScaled (35644945060650769/50000000000000000:ℚ) (6072575780463,6077171667785), powerIntervalFromScaled (89855563881988253/100000000000000000:ℚ) (8541386492589,8543429219838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927)⟩,⟨powerIntervalFromScaled (57051687511820769/50000000000000000:ℚ) (12143002384205,12146584426270), powerIntervalFromScaled (133929879316128253/100000000000000000:ℚ) (15371821907399,15381864574802)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32556568638843,32739209747213), powerIntervalFromScaled (5724464303/3212184000:ℚ) (33843218824540,34039330248382)⟩,⟨powerIntervalFromScaled (1143844451649816383/1000000000000000000:ℚ) (12187049062516,12190711146691), powerIntervalFromScaled (340239935239609343/250000000000000000:ℚ) (15739098148907,15749945654634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28616141847654,28759088248513), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29685152483252,29838625022618)⟩,⟨powerIntervalFromScaled (749801772530916383/1000000000000000000:ℚ) (6541530693670,6545742928018), powerIntervalFromScaled (235222304595509343/250000000000000000:ℚ) (9141079645679,9142324845458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536)⟩,⟨powerIntervalFromScaled (1186135341010416383/1000000000000000000:ℚ) (12855922032107,12860828877165), powerIntervalFromScaled (347501206743459343/250000000000000000:ℚ) (16235917327028,16247874255640)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (33843218824540,34039330248382), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35156129438149,35366227600441)⟩,⟨powerIntervalFromScaled (601005399839770211/500000000000000000:ℚ) (13109948839287,13115342454521), powerIntervalFromScaled (1425445280950764861/1000000000000000000:ℚ) (16848790675790,16862147999347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29685152483252,29838625022618), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30774807686151,30939199274691)⟩,⟨powerIntervalFromScaled (393102082775370211/500000000000000000:ℚ) (7014973313634,7018746511338), powerIntervalFromScaled (982742448375764861/1000000000000000000:ℚ) (9746678525140,9747057840666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875)⟩,⟨powerIntervalFromScaled (615375877573120211/500000000000000000:ℚ) (13573870496203,13580172318770), powerIntervalFromScaled (1440247274494164861/1000000000000000000:ℚ) (17106908216624,17120865560746)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35156129438149,35366227600441), powerIntervalFromScaled (23523028523/12848736000:ℚ) (35822448737872,36039735764382)⟩,⟨powerIntervalFromScaled (40534039103087229/31250000000000000:ℚ) (14664171477388,14672701374163), powerIntervalFromScaled (1421997268983707459/1000000000000000000:ℚ) (16788845016325,16802063848200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30774807686151,30939199274691), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31327389159698,31497388973043)⟩,⟨powerIntervalFromScaled (26842408628093479/31250000000000000:ℚ) (7992420327079,7995137274151), powerIntervalFromScaled (967762589849807459/1000000000000000000:ℚ) (9528492565829,9529190602264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391)⟩,⟨powerIntervalFromScaled (40991680036549729/31250000000000000:ℚ) (14908477326455,14917523733397), powerIntervalFromScaled (1429468234984607459/1000000000000000000:ℚ) (16918818530935,16932338050096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (35822448737872,36039735764382), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (663432436893487231/500000000000000000:ℚ) (15162255769676,15171845165900), powerIntervalFromScaled (1453644065268910241/1000000000000000000:ℚ) (17341603376311,17356111442888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31327389159698,31497388973043), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (438679457984787231/500000000000000000:ℚ) (8246071599177,8248483891326), powerIntervalFromScaled (987733500536510241/1000000000000000000:ℚ) (9819726613781,9819997561234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (667127866284537231/500000000000000000:ℚ) (15286713067416,15296571124802), powerIntervalFromScaled (1453644065268910241/1000000000000000000:ℚ) (17341603376311,17356111442888)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T5Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T5Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (439453256134,445978622712), powerIntervalFromScaled (461763727/1070728000:ℚ) (1681319261643,1695519472395)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (470943473562243423/1000000000000000000:ℚ) (3295927761604,3301480789618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (1017471559/3212184000:ℚ) (874038074061,884144262012)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (504779312692743423/1000000000000000000:ℚ) (3650828070895,3656411854677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1681319261643,1695519472395), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2627834131289,2644452037640)⟩,⟨powerIntervalFromScaled (248678137982037463/1000000000000000000:ℚ) (1285908101216,1289914742389), powerIntervalFromScaled (135802786110872319/250000000000000000:ℚ) (4067816995606,4073370310116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (874038074061,884144262012), powerIntervalFromScaled (536919011/1284873600:ℚ) (1572615516734,1586397704236)⟩,⟨powerIntervalFromScaled (354483571322437463/1000000000000000000:ℚ) (2168375813139,2173408936810), powerIntervalFromScaled (155984815800422319/250000000000000000:ℚ) (4989457938623,4994722134021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006), powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651)⟩,⟨powerIntervalFromScaled (406397337880937463/1000000000000000000:ℚ) (2652280826816,2657625059951), powerIntervalFromScaled (166659637938897319/250000000000000000:ℚ) (5500804014228,5505792897899)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2627834131289,2644452037640), powerIntervalFromScaled (499341369/856582400:ℚ) (3185167015569,3202402570340)⟩,⟨powerIntervalFromScaled (389141362059092207/1000000000000000000:ℚ) (2487972045672,2493227027251), powerIntervalFromScaled (531902559406231363/1000000000000000000:ℚ) (3943616520190,3949186006994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1572615516734,1586397704236), powerIntervalFromScaled (6018842047/12848736000:ℚ) (2003472500037,2018723600092)⟩,⟨powerIntervalFromScaled (507509259083892207/1000000000000000000:ℚ) (3679967267867,3685551179453), powerIntervalFromScaled (637424420861731363/1000000000000000000:ℚ) (5149213239419,5154399591531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1464171969050,1477501650132)⟩,⟨powerIntervalFromScaled (561631454079892207/1000000000000000000:ℚ) (4272755291466,4278269426792), powerIntervalFromScaled (689085735217831363/1000000000000000000:ℚ) (5775977801066,5780788248873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3185167015569,3202402570340), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820)⟩,⟨powerIntervalFromScaled (411087083143711731/1000000000000000000:ℚ) (2697516330634,2702882381749), powerIntervalFromScaled (549751695509942591/1000000000000000000:ℚ) (4140213863936,4145755086931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (2003472500037,2018723600092), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (542151735590511731/1000000000000000000:ℚ) (4056129177541,4061684261834), powerIntervalFromScaled (667921147063142591/1000000000000000000:ℚ) (5516410359748,5521389672036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1464171969050,1477501650132), powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934)⟩,⟨powerIntervalFromScaled (596929161932311731/1000000000000000000:ℚ) (4674391344711,4679786085832), powerIntervalFromScaled (721851200161842591/1000000000000000000:ℚ) (6185307234868,6189815753456)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3799390585033,3816773810820), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4128016484481,4145280881172)⟩,⟨powerIntervalFromScaled (451935889004390937/1000000000000000000:ℚ) (3101745311632,3107257340408), powerIntervalFromScaled (521502683295312659/1000000000000000000:ℚ) (3830495099116,3836074157684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2753878298685,2770680918609)⟩,⟨powerIntervalFromScaled (589395885260690937/1000000000000000000:ℚ) (4587703040024,4593128140457), powerIntervalFromScaled (652467282065512659/1000000000000000000:ℚ) (5329321067093,5334410658599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934), powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979)⟩,⟨powerIntervalFromScaled (643905037523690937/1000000000000000000:ℚ) (5226561337943,5231707286629), powerIntervalFromScaled (707113905201412659/1000000000000000000:ℚ) (6000083980936,6004734378691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4128016484481,4145280881172), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4471076109402,4488084886509)⟩,⟨powerIntervalFromScaled (112728122923782683/250000000000000000:ℚ) (3091398219688,3096907556181), powerIntervalFromScaled (519425958807829217/1000000000000000000:ℚ) (3808033282361,3813613643330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2753878298685,2770680918609), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3032118688214,3049234259221)⟩,⟨powerIntervalFromScaled (148699388605982683/250000000000000000:ℚ) (4649809211785,4655212811455), powerIntervalFromScaled (656839777387429217/1000000000000000000:ℚ) (5382045115645,5387104621779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979), powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850)⟩,⟨powerIntervalFromScaled (162158700715257683/250000000000000000:ℚ) (5283246066888,5288361302545), powerIntervalFromScaled (711247914250729217/1000000000000000000:ℚ) (6051858722649,6056470322767)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4471076109402,4488084886509), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4828634844112,4845245183391)⟩,⟨powerIntervalFromScaled (11152013645735781/25000000000000000:ℚ) (3042695145145,3048191100609), powerIntervalFromScaled (256769040456147671/500000000000000000:ℚ) (3744581569611,3750164520190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3032118688214,3049234259221), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3324542855009,3341857421598)⟩,⟨powerIntervalFromScaled (14910483050218281/25000000000000000:ℚ) (4668507975190,4673904854354), powerIntervalFromScaled (328716911515547671/500000000000000000:ℚ) (5389221053814,5394276404514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250)⟩,⟨powerIntervalFromScaled (16229416673588281/25000000000000000:ℚ) (5289752677864,5294864328922), powerIntervalFromScaled (355599323475297671/500000000000000000:ℚ) (6051240852315,6055852919406)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4828634844112,4845245183391), powerIntervalFromScaled (37106653447/51394944000:ℚ) (5012871233848,5029226960964)⟩,⟨powerIntervalFromScaled (456211485583627301/1000000000000000000:ℚ) (3145093892862,3150616633580), powerIntervalFromScaled (245554916577254033/500000000000000000:ℚ) (3506047461350,3511625323095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3324542855009,3341857421598), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3476097130339,3493466346951)⟩,⟨powerIntervalFromScaled (609787546984927301/1000000000000000000:ℚ) (4823557253081,4828894073567), powerIntervalFromScaled (320759516032404033/500000000000000000:ℚ) (5198040529510,5203201579609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2955793084216,2972835300320)⟩,⟨powerIntervalFromScaled (661850651648027301/1000000000000000000:ℚ) (5442671640513,5447695584678), powerIntervalFromScaled (347115461976704033/500000000000000000:ℚ) (5839657095295,5844423383748)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1363111160286,1375984916463), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (5012871233848,5029226960964), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5200755979168,5216819206385)⟩,⟨powerIntervalFromScaled (450839636316883953/1000000000000000000:ℚ) (3090662036988,3096171179928), powerIntervalFromScaled (242714926146810959/500000000000000000:ℚ) (3446444251804,3452017061246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3476097130339,3493466346951), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3631224931944,3648617800468)⟩,⟨powerIntervalFromScaled (607659776908583953/1000000000000000000:ℚ) (4798769791932,4804116727748), powerIntervalFromScaled (319553631322260959/500000000000000000:ℚ) (5169262801295,5174438848397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2955793084216,2972835300320), powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109)⟩,⟨powerIntervalFromScaled (658925126844483953/1000000000000000000:ℚ) (5407249209783,5412294056900), powerIntervalFromScaled (345568833628410959/500000000000000000:ℚ) (5801346567249,5806139549573)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5200755979168,5216819206385), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5587500849614,5602862595632)⟩,⟨powerIntervalFromScaled (85008241648632283/200000000000000000:ℚ) (2833557324318,2838982130169), powerIntervalFromScaled (9807766305675429/20000000000000000:ℚ) (3498457965537,3504035269897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3631224931944,3648617800468), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3952236327859,3969580286496)⟩,⟨powerIntervalFromScaled (117673887831352283/200000000000000000:ℚ) (4575931779670,4581360812057), powerIntervalFromScaled (12946828400123429/20000000000000000:ℚ) (5267725760372,5272849497347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267)⟩,⟨powerIntervalFromScaled (127545371355932283/200000000000000000:ℚ) (5152814647234,5157999157012), powerIntervalFromScaled (13971725404273429/20000000000000000:ℚ) (5893736072122,5898464031816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5587500849614,5602862595632), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5988928959727,6003429311897)⟩,⟨powerIntervalFromScaled (20443124341192179/50000000000000000:ℚ) (2676028053486,2681383885101), powerIntervalFromScaled (29572536833633089/62500000000000000:ℚ) (3318823731016,3324380428990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3952236327859,3969580286496), powerIntervalFromScaled (574496653/856582400:ℚ) (4287645932911,4304807456022)⟩,⟨powerIntervalFromScaled (28936233620567179/50000000000000000:ℚ) (4465802215797,4471265794480), powerIntervalFromScaled (39792940094601839/62500000000000000:ℚ) (5140435918222,5145626744456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233)⟩,⟨powerIntervalFromScaled (31287729679512179/50000000000000000:ℚ) (5010869277693,5016123484722), powerIntervalFromScaled (42877907312270589/62500000000000000:ℚ) (5738468619844,5743304581708)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5988928959727,6003429311897), powerIntervalFromScaled (536919011/642436800:ℚ) (6836064429541,6848340786945)⟩,⟨powerIntervalFromScaled (345956033321123191/1000000000000000000:ℚ) (2091931242333,2096901070528), powerIntervalFromScaled (18764718607853879/40000000000000000:ℚ) (3277114188429,3282664020336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4287645932911,4304807456022), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778)⟩,⟨powerIntervalFromScaled (528960554737823191/1000000000000000000:ℚ) (3911508484490,3917081194512), powerIntervalFromScaled (25569850715117879/40000000000000000:ℚ) (5170920044803,5176095234839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233), powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615)⟩,⟨powerIntervalFromScaled (570063244254123191/1000000000000000000:ℚ) (4367639205743,4373130108643), powerIntervalFromScaled (27451922007269879/40000000000000000:ℚ) (5741569988548,5746403854894)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6836064429541,6848340786945), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (222041778523062769/500000000000000000:ℚ) (3022639465074,3028129567568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5001923813402,5018295572778), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (8870952787164441/40000000000000000:ℚ) (1086213376957,1089876750219), powerIntervalFromScaled (313748809330012769/500000000000000000:ℚ) (5031455517264,5036699990040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (8870952787164441/40000000000000000:ℚ) (1086213376957,1089876750219), powerIntervalFromScaled (334326081232462769/500000000000000000:ℚ) (5525311557124,5530285380318)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15750765417904,15784714908879)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4507814908879/10000000000000:ℚ) (3090074534559,3095583522846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15750765417904,15784714908879), powerIntervalFromScaled (574496653/428291200:ℚ) (18583479037009,18638137253856)⟩,⟨powerIntervalFromScaled (61004801919352283/200000000000000000:ℚ) (1737571036066,1742189365830), powerIntervalFromScaled (27057783462185879/40000000000000000:ℚ) (5620482043974,5625395826907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12839058952284,12854274451970), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15394255038679,15425762236233)⟩,⟨powerIntervalFromScaled (2770672606952283/200000000000000000:ℚ) (18229539434,18404766709), powerIntervalFromScaled (14208283391693879/40000000000000000:ℚ) (2174902201607,2179940537463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16553238281132,16592824766918)⟩,⟨powerIntervalFromScaled (16743191355272283/200000000000000000:ℚ) (258398998260,259835763546), powerIntervalFromScaled (18876533514433879/40000000000000000:ℚ) (3305937197922,3311491859918)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18583479037009,18638137253856), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20092465815535,20159019947613)⟩,⟨powerIntervalFromScaled (13339324196735781/25000000000000000:ℚ) (3961884314300,3967451790106), powerIntervalFromScaled (373619485219860959/500000000000000000:ℚ) (6508602052069,6512842932641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15394255038679,15425762236233), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16763565793801,16804660818446)⟩,⟨powerIntervalFromScaled (5366264200910781/25000000000000000:ℚ) (1035183569226,1038750646879), powerIntervalFromScaled (205901528761510959/500000000000000000:ℚ) (2704443962729,2709813253053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16553238281132,16592824766918), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18180961374577,18232543388584)⟩,⟨powerIntervalFromScaled (8263722307043281/25000000000000000:ℚ) (1956074222320,1960920992216), powerIntervalFromScaled (277295657268410959/500000000000000000:ℚ) (4194046909195,4199577894767)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20092465815535,20159019947613), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900)⟩,⟨powerIntervalFromScaled (620330558675090937/1000000000000000000:ℚ) (4946981893891,4952265491470), powerIntervalFromScaled (851153602345929217/1000000000000000000:ℚ) (7885629166595,7888470752083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16763565793801,16804660818446), powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376)⟩,⟨powerIntervalFromScaled (287440556501690937/1000000000000000000:ℚ) (1591973169663,1596416395637), powerIntervalFromScaled (501454536293529217/1000000000000000000:ℚ) (3615440476111,3621023630078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18180961374577,18232543388584), powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736)⟩,⟨powerIntervalFromScaled (429180114579290937/1000000000000000000:ℚ) (2874320102702,2879760561716), powerIntervalFromScaled (672257292329529217/1000000000000000000:ℚ) (5569276788204,5574223181253)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900), powerIntervalFromScaled (443741869/302323200:ℚ) (22472446099739,22558848974592)⟩,⟨powerIntervalFromScaled (185447912658762599/250000000000000000:ℚ) (6438788912603,6443089690405), powerIntervalFromScaled (868773294526042591/1000000000000000000:ℚ) (8127410194958,8129966502581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18194385365596,18246069290376), powerIntervalFromScaled (11591833963/8565824000:ℚ) (18932943576585,18990306344746)⟩,⟨powerIntervalFromScaled (98718918672162599/250000000000000000:ℚ) (2542198023122,2547484228971), powerIntervalFromScaled (511919031541442591/1000000000000000000:ℚ) (3727193798766,3732777175478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736), powerIntervalFromScaled (14535494113/10278988800:ℚ) (20773589631483,20845693226945)⟩,⟨powerIntervalFromScaled (141088729536562599/250000000000000000:ℚ) (4303329450459,4308836445189), powerIntervalFromScaled (697457719761342591/1000000000000000000:ℚ) (5879707831147,5884445805952)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22472446099739,22558848974592), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23296961195319,23390528312826)⟩,⟨powerIntervalFromScaled (784629074199611731/1000000000000000000:ℚ) (6994268655512,6998062090239), powerIntervalFromScaled (91636183101973941/100000000000000000:ℚ) (8792032040772,8793748946014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (18932943576585,18990306344746), powerIntervalFromScaled (1041916289/755808000:ℚ) (19686977013582,19750279574331)⟩,⟨powerIntervalFromScaled (430678821884211731/1000000000000000000:ℚ) (2889126496865,2894572423806), powerIntervalFromScaled (55233695717023941/100000000000000000:ℚ) (4168942957926,4174478848721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/10278988800:ℚ) (20773589631483,20845693226945), powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280)⟩,⟨powerIntervalFromScaled (614743427374011731/1000000000000000000:ℚ) (4881449718688,4886762163754), powerIntervalFromScaled (75309942746513941/100000000000000000:ℚ) (6583979755529,6588154690939)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23296961195319,23390528312826), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24137119771718,24238130563925)⟩,⟨powerIntervalFromScaled (826606893390349227/1000000000000000000:ℚ) (7552734994865,7555950910929), powerIntervalFromScaled (963119028927631363/1000000000000000000:ℚ) (9461180960248,9461975804594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19686977013582,19750279574331), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20456517217618,20526023970962)⟩,⟨powerIntervalFromScaled (465608475216649227/1000000000000000000:ℚ) (3241043049689,3246586294693), powerIntervalFromScaled (591908369631331363/1000000000000000000:ℚ) (4616557148052,4621972416881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280), powerIntervalFromScaled (296642737/201548800:ℚ) (22603250123151,22690780042035)⟩,⟨powerIntervalFromScaled (664737311597349227/1000000000000000000:ℚ) (5477696304361,5482699236696), powerIntervalFromScaled (808383976738631363/1000000000000000000:ℚ) (7308607082850,7312083437211)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24137119771718,24238130563925), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24563074419727,24667912836507)⟩,⟨powerIntervalFromScaled (889473483064418759/1000000000000000000:ℚ) (8414444012538,8416647526138), powerIntervalFromScaled (965653910232456387/1000000000000000000:ℚ) (9497906788709,9498648903351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20456517217618,20526023970962), powerIntervalFromScaled (72799263463/51394944000:ℚ) (20847112073724,20919821138145)⟩,⟨powerIntervalFromScaled (521413227654418759/1000000000000000000:ℚ) (3829526673263,3835105792112), powerIntervalFromScaled (590844740396256387/1000000000000000000:ℚ) (4604335017824,4609754484640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22603250123151,22690780042035), powerIntervalFromScaled (30554201911/20557977600:ℚ) (23073372241766,23164982590264)⟩,⟨powerIntervalFromScaled (736086518207718759/1000000000000000000:ℚ) (6365931690765,6370293754070), powerIntervalFromScaled (815360885608156387/1000000000000000000:ℚ) (7401770169919,7405148572665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3499092489171,3516467239289), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24563074419727,24667912836507), powerIntervalFromScaled (9916753669/6424368000:ℚ) (24992950749659,25101687844008)⟩,⟨powerIntervalFromScaled (910309061065792207/1000000000000000000:ℚ) (8706569995105,8708399226950), powerIntervalFromScaled (987889623489475501/1000000000000000000:ℚ) (9822014427026,9822281967146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (20847112073724,20919821138145), powerIntervalFromScaled (122414859/85658240:ℚ) (21241595219017,21317573966194)⟩,⟨powerIntervalFromScaled (538712826465492207/1000000000000000000:ℚ) (4018264387659,4023824853969), powerIntervalFromScaled (609478235708075501/1000000000000000000:ℚ) (4819951380599,4825289684606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30554201911/20557977600:ℚ) (23073372241766,23164982590264), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312)⟩,⟨powerIntervalFromScaled (761338843269692207/1000000000000000000:ℚ) (6690426617378,6694506202462), powerIntervalFromScaled (842157807919875501/1000000000000000000:ℚ) (7763095681704,7766077577710)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (24992950749659,25101687844008), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25426752310229,25539459528057)⟩,⟨powerIntervalFromScaled (465462242672683291/500000000000000000:ℚ) (8998745445844,9000185479346), powerIntervalFromScaled (252477255853372319/250000000000000000:ℚ) (10146171129912,10146394783890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21241595219017,21317573966194), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21639970455319,21719286674599)⟩,⟨powerIntervalFromScaled (277894466140583291/500000000000000000:ℚ) (4207402972598,4212931255494), powerIntervalFromScaled (156972934516922319/250000000000000000:ℚ) (5036114079874,5041356332101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312), powerIntervalFromScaled (2076499159/1370531840:ℚ) (24028903289857,24128947350867)⟩,⟨powerIntervalFromScaled (393244113111583291/500000000000000000:ℚ) (7018709399995,7022478936126), powerIntervalFromScaled (217214451423622319/250000000000000000:ℚ) (8128575521848,8131130427849)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3890453522845,3907816772522), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25426752310229,25539459528057), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25864482624386,25981231801981)⟩,⟨powerIntervalFromScaled (475659222590849629/500000000000000000:ℚ) (9290815596882,9291852208723), powerIntervalFromScaled (206342125376078439/200000000000000000:ℚ) (10470155737363,10470886469524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21639970455319,21719286674599), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22042241554637,22124963450134)⟩,⟨powerIntervalFromScaled (286320129845349629/500000000000000000:ℚ) (4396772076398,4402255215735), powerIntervalFromScaled (129216758339138439/200000000000000000:ℚ) (5252648586264,5257780515453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1370531840:ℚ) (24028903289857,24128947350867), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24514323006560,24618721541936)⟩,⟨powerIntervalFromScaled (405766771572249629/500000000000000000:ℚ) (7350616448764,7354048855883), powerIntervalFromScaled (179091920175178439/200000000000000000:ℚ) (8498044122783,8500142071276)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25864482624386,25981231801981), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26306145189698,26427008551234)⟩,⟨powerIntervalFromScaled (242872415763657483/250000000000000000:ℚ) (9582629931772,9583249584780), powerIntervalFromScaled (210658597756081449/200000000000000000:ℚ) (10794079323150,10795332288883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22042241554637,22124963450134), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22448412259664,22534608447393)⟩,⟨powerIntervalFromScaled (147316389019932483/250000000000000000:ℚ) (4586207889076,4591633491475), powerIntervalFromScaled (132810595679261449/200000000000000000:ℚ) (5469386563908,5474394512180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24514323006560,24618721541936), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25004852633750,25113698175747)⟩,⟨powerIntervalFromScaled (209118425318007483/250000000000000000:ℚ) (7685990135137,7689058823943), powerIntervalFromScaled (184392390246341449/200000000000000000:ℚ) (8871341567381,8872953106584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26306145189698,26427008551234), powerIntervalFromScaled (819326371/513949440:ℚ) (26751743478747,26876793633819)⟩,⟨powerIntervalFromScaled (24785922327241951/25000000000000000:ℚ) (9874041982648,9874231818539), powerIntervalFromScaled (134331837526063271/125000000000000000:ℚ) (11117789414610,11119579047541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22448412259664,22534608447393), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22858486284247,22948225789315)⟩,⟨powerIntervalFromScaled (15141590002156951/25000000000000000:ℚ) (4775552692082,4780908926350), powerIntervalFromScaled (85224739469763271/125000000000000000:ℚ) (5686165468129,5691036386124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25004852633750,25113698175747), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629)⟩,⟨powerIntervalFromScaled (21532690937371951/25000000000000000:ℚ) (8024678352979,8027357224536), powerIntervalFromScaled (118545456073688271/125000000000000000:ℚ) (9248313191925,9249409385334)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (89/128:ℚ) (4628301884959,4645151448016)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26751743478747,26876793633819), powerIntervalFromScaled (164514926137/102789888000:ℚ) (26976019598113,27103190498331)⟩,⟨powerIntervalFromScaled (63978454014586481/62500000000000000:ℚ) (10350068323750,10350609298883), powerIntervalFromScaled (1073054348542667147/1000000000000000000:ℚ) (11093432007202,11095180754645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22858486284247,22948225789315), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23064988194180,23156525369414)⟩,⟨powerIntervalFromScaled (39645596548961481/62500000000000000:ℚ) (5112406021788,5117610983565), powerIntervalFromScaled (678387835650967147/1000000000000000000:ℚ) (5644296635752,5649195011044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629), powerIntervalFromScaled (64371473929/41115955200:ℚ) (25750239696193,25865930523853)⟩,⟨powerIntervalFromScaled (56158166348055231/62500000000000000:ℚ) (8541036544915,8543079719358), powerIntervalFromScaled (949328351094867147/1000000000000000000:ℚ) (9262182781989,9263259564905)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4628301884959,4645151448016), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (26976019598113,27103190498331), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27201280939496,27330590880698)⟩,⟨powerIntervalFromScaled (1033586531546719647/1000000000000000000:ℚ) (10498184948454,10498960273708), powerIntervalFromScaled (1083440112804858529/1000000000000000000:ℚ) (11251808222341,11253824262238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23064988194180,23156525369414), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23272467313865,23365819567695)⟩,⟨powerIntervalFromScaled (642483391153419647/1000000000000000000:ℚ) (5209561828929,5214716807129), powerIntervalFromScaled (686962981504558529/1000000000000000000:ℚ) (5749771092268,5754599405103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64371473929/41115955200:ℚ) (25750239696193,25865930523853), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26001262698549,26119282184871)⟩,⟨powerIntervalFromScaled (911008541354719647/1000000000000000000:ℚ) (8716432578882,8718248912513), powerIntervalFromScaled (962309243222158529/1000000000000000000:ℚ) (9449458281190,9450269911145)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27201280939496,27330590880698), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27427527930108,27558995255628)⟩,⟨powerIntervalFromScaled (1043461243713674163/1000000000000000000:ℚ) (10646125215531,10647137785737), powerIntervalFromScaled (1093769822998941951/1000000000000000000:ℚ) (11410041608116,11412328086964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23272467313865,23365819567695), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23480924099629,23576108890848)⟩,⟨powerIntervalFromScaled (650579881150574163/1000000000000000000:ℚ) (5306614196283,5311716501635), powerIntervalFromScaled (695481186520941951/1000000000000000000:ℚ) (5855164809741,5859920184337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26001262698549,26119282184871), powerIntervalFromScaled (21654919801/13705318400:ℚ) (26253567107078,26373938820472)⟩,⟨powerIntervalFromScaled (923459419618974163/1000000000000000000:ℚ) (8892587655251,8894170785349), powerIntervalFromScaled (975264179483341951/1000000000000000000:ℚ) (9637556843156,9638096496199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4851573509595,4868153927373), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27427527930108,27558995255628), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27654760995665,27788404096194)⟩,⟨powerIntervalFromScaled (42131170193741741/40000000000000000:ℚ) (10793872190360,10795124817377), powerIntervalFromScaled (220808663303176289/200000000000000000:ℚ) (11568114576209,11570674553897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23480924099629,23576108890848), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23690359006081,23787393843678)⟩,⟨powerIntervalFromScaled (26344754871825741/40000000000000000:ℚ) (5403545357403,5408592369909), powerIntervalFromScaled (140788458252856289/200000000000000000:ℚ) (5960459462567,5965139096035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21654919801/13705318400:ℚ) (26253567107078,26373938820472), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549)⟩,⟨powerIntervalFromScaled (37435326901621741/40000000000000000:ℚ) (9069484538540,9070828163949), powerIntervalFromScaled (197638604330276289/200000000000000000:ℚ) (9826460889451,9826721804967)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27654760995665,27788404096194), powerIntervalFromScaled (11140902259/6852659200:ℚ) (27882980560401,28018817873838)⟩,⟨powerIntervalFromScaled (132880052591516109/125000000000000000:ℚ) (10941409151024,10942904564218), powerIntervalFromScaled (1114260432625787633/1000000000000000000:ℚ) (11726009750641,11728846200906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23690359006081,23787393843678), powerIntervalFromScaled (155343305981/102789888000:ℚ) (23900772486128,23999674929120)⟩,⟨powerIntervalFromScaled (83325027721716109/125000000000000000:ℚ) (5500337842021,5505327010565), powerIntervalFromScaled (712346138153987633/1000000000000000000:ℚ) (6065637016271,6070238178229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549), powerIntervalFromScaled (3856355581/2418585600:ℚ) (26762022721101,26887169880117)⟩,⟨powerIntervalFromScaled (118534959733766109/125000000000000000:ℚ) (9247106255693,9248204136720), powerIntervalFromScaled (1001095633253687633/1000000000000000000:ℚ) (10016128579731,10016153099116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5080409451184,5096663789112), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (27882980560401,28018817873838), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28112187047082,28250237058386)⟩,⟨powerIntervalFromScaled (107274459882490751/100000000000000000:ℚ) (11088719583954,11090460430678), powerIntervalFromScaled (70276313277376969/62500000000000000:ℚ) (11883709963518,11886825774410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (23900772486128,23999674929120), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24112164990986,24212952648254)⟩,⟨powerIntervalFromScaled (67452379139760751/100000000000000000:ℚ) (5596974467720,5601903309663), powerIntervalFromScaled (45043285714051969/62500000000000000:ℚ) (6170679719559,6175199751736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2418585600:ℚ) (26762022721101,26887169880117), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27018175209302,27145745729343)⟩,⟨powerIntervalFromScaled (96064881489490751/100000000000000000:ℚ) (9425436087793,9426282046087), powerIntervalFromScaled (63373242470858219/62500000000000000:ℚ) (10206299812212,10206616400715)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28112187047082,28250237058386), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28342380877010,28482662118059)⟩,⟨powerIntervalFromScaled (1082391648182910677/1000000000000000000:ℚ) (11235787179750,11237776025830), powerIntervalFromScaled (226904979772326961/200000000000000000:ℚ) (12041198250910,12044596225259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24112164990986,24212952648254), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24324536970197,24427227500318)⟩,⟨powerIntervalFromScaled (682389442573310677/1000000000000000000:ℚ) (5693438332015,5698304432784), powerIntervalFromScaled (145796287417506961/200000000000000000:ℚ) (6275570096736,6280006412569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27018175209302,27145745729343), powerIntervalFromScaled (66151330351/41115955200:ℚ) (27275611669130,27405629403566)⟩,⟨powerIntervalFromScaled (972990464404910677/1000000000000000000:ℚ) (9604457562167,9605045480602), powerIntervalFromScaled (205364325482466961/200000000000000000:ℚ) (10397218735951,10397833964755)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5314824245866,5330694220267), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28342380877010,28482662118059), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28573562470041,28716093519487)⟩,⟨powerIntervalFromScaled (1091981429447037463/1000000000000000000:ℚ) (11382595829130,11384835159347), powerIntervalFromScaled (572285968283318523/500000000000000000:ℚ) (12198457848887,12202140704770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24324536970197,24427227500318), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24537888871636,24642499982724)⟩,⟨powerIntervalFromScaled (690197038765737463/1000000000000000000:ℚ) (5789712804819,5794513817488), powerIntervalFromScaled (368606291445168523/500000000000000000:ℚ) (6380290940479,6384641024704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (27275611669130,27405629403566), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322)⟩,⟨powerIntervalFromScaled (985304508659037463/1000000000000000000:ℚ) (9784154444843,9784478267390), powerIntervalFromScaled (519822372725068523/500000000000000000:ℚ) (10588868819067,10589789196426)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28573562470041,28716093519487), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28805732244589,28950531727716)⟩,⟨powerIntervalFromScaled (68844612800390603/62500000000000000:ℚ) (11529129619055,11531621837637), powerIntervalFromScaled (1154561971947243423/1000000000000000000:ℚ) (12355472189701,12359442560913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24537888871636,24642499982724), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24752221141533,24858770591074)⟩,⟨powerIntervalFromScaled (43621652810359353/62500000000000000:ℚ) (5885781521263,5890515166129), powerIntervalFromScaled (745385858283043423/1000000000000000000:ℚ) (6484825304971,6489086713202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322), powerIntervalFromScaled (889928211/548212736:ℚ) (27794339040868,27929323046372)⟩,⟨powerIntervalFromScaled (62349426959615603/62500000000000000:ℚ) (9964510733380,9964564464975), powerIntervalFromScaled (1052441103812843423/1000000000000000000:ℚ) (10781233757350,10782465728705)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28805732244589,28950531727716), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29038890617642,29185977206225)⟩,⟨powerIntervalFromScaled (55549431898218327/50000000000000000:ℚ) (11675372828970,11678120260077), powerIntervalFromScaled (116449485308608551/100000000000000000:ℚ) (12512224898104,12516485334630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24752221141533,24858770591074), powerIntervalFromScaled (26431927611/17131648000:ℚ) (24967534224476,25076039819169)⟩,⟨powerIntervalFromScaled (35281876382938327/50000000000000000:ℚ) (5981628374867,5986292439017), powerIntervalFromScaled (75350111438048551/100000000000000000:ℚ) (6589156499322,6593326857629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (27794339040868,27929323046372), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28055631215078,28193134417718)⟩,⟨powerIntervalFromScaled (50492465879613327/50000000000000000:ℚ) (10145288356419,10145510650018), powerIntervalFromScaled (106521057423538551/100000000000000000:ℚ) (10974297467639,10975847415741)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29038890617642,29185977206225), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29273038004768,29422430416932)⟩,⟨powerIntervalFromScaled (280101448527437837/250000000000000000:ℚ) (11821309927199,11824314815416), powerIntervalFromScaled (587185214859536743/500000000000000000:ℚ) (12668699787790,12673252756281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (24967534224476,25076039819169), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25183828563431,25294308159027)⟩,⟨powerIntervalFromScaled (178317538698287837/250000000000000000:ℚ) (6077237511013,6081829847882), powerIntervalFromScaled (380779101964286743/500000000000000000:ℚ) (6693268081316,6697345085793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28055631215078,28193134417718), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28318209885555,28458256419631)⟩,⟨powerIntervalFromScaled (255519963463337837/250000000000000000:ℚ) (10326634442773,10327138635111), powerIntervalFromScaled (538976514994486743/500000000000000000:ℚ) (11168044081514,11169918326549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29273038004768,29422430416932), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29508174820127,29659891820208)⟩,⟨powerIntervalFromScaled (1129765139884674169/1000000000000000000:ℚ) (11966925567455,11970190078282), powerIntervalFromScaled (592094276600749719/500000000000000000:ℚ) (12824880857966,12829728742214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25183828563431,25294308159027), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25401104599752,25513576100897)⟩,⟨powerIntervalFromScaled (720844195750974169/1000000000000000000:ℚ) (6172593320729,6177111849660), powerIntervalFromScaled (384778490635199719/500000000000000000:ℚ) (6797143851419,6801125267747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28318209885555,28458256419631), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671)⟩,⟨powerIntervalFromScaled (1034282327963374169/1000000000000000000:ℚ) (10508587436812,10509379340897), powerIntervalFromScaled (545334172923899719/500000000000000000:ℚ) (11362457939250,11364662738968)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29508174820127,29659891820208), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29744301476483,29898361874889)⟩,⟨powerIntervalFromScaled (1139066543356177127/1000000000000000000:ℚ) (12112204585477,12115730805826), powerIntervalFromScaled (149243634559468121/125000000000000000:ℚ) (12980752290046,12985897391462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25401104599752,25513576100897), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25619362773191,25733844133268)⟩,⟨powerIntervalFromScaled (728359521318677127/1000000000000000000:ℚ) (6267680434750,6272123140539), powerIntervalFromScaled (97187162789205621/125000000000000000:ℚ) (6900767847061,6904651510067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671), powerIntervalFromScaled (67931186773/41115955200:ℚ) (28847229212640,28992435090713)⟩,⟨powerIntervalFromScaled (1046456629067777127/1000000000000000000:ℚ) (10691132257054,10692217625508), powerIntervalFromScaled (137919549757268121/125000000000000000:ℚ) (11557523584039,11560065133893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29744301476483,29898361874889), powerIntervalFromScaled (1695690209/1007744000:ℚ) (29981418385210,30137841038284)⟩,⟨powerIntervalFromScaled (1148309873987503357/1000000000000000000:ℚ) (12257131995784,12260921934469), powerIntervalFromScaled (1203651854038927107/1000000000000000000:ℚ) (13136298444449,13141742982546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25619362773191,25733844133268), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25838603521916,25955112742889)⟩,⟨powerIntervalFromScaled (735816003658303357/1000000000000000000:ℚ) (6362483717835,6366848650278), powerIntervalFromScaled (785379024499427107/1000000000000000000:ℚ) (7004124337170,7007908150381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (28847229212640,28992435090713), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964)⟩,⟨powerIntervalFromScaled (1058602647603203357/1000000000000000000:ℚ) (10874254022032,10875638547238), powerIntervalFromScaled (1116017064306927107/1000000000000000000:ℚ) (11753225756452,11756110189733)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (29981418385210,30137841038284), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30219525956305,30378329766187)⟩,⟨powerIntervalFromScaled (289373750652654381/250000000000000000:ℚ) (12401692988537,12405748576776), powerIntervalFromScaled (1213296741912297457/1000000000000000000:ℚ) (13291503857511,13297249970382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25838603521916,25955112742889), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26058827282517,26177382414777)⟩,⟨powerIntervalFromScaled (185803379070304381/250000000000000000:ℚ) (6456988263354,6461273536790), powerIntervalFromScaled (793202006771297457/1000000000000000000:ℚ) (7107197816941,7110879752128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29381401992442,29531864583989)⟩,⟨powerIntervalFromScaled (267680068817829381/250000000000000000:ℚ) (11057938044808,11059627359070), powerIntervalFromScaled (1128650223692497457/1000000000000000000:ℚ) (11949549389138,11952782777117)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30219525956305,30378329766187), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30458624598396,30619828512888)⟩,⟨powerIntervalFromScaled (233324360279817607/200000000000000000:ℚ) (12545872926511,12550196018416), powerIntervalFromScaled (305720899402832679/250000000000000000:ℚ) (13446353238505,13452402983308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26058827282517,26177382414777), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26280034490022,26400653632230)⟩,⟨powerIntervalFromScaled (150110386804057607/200000000000000000:ℚ) (6551179388089,6555383180929), powerIntervalFromScaled (200241527386382679/250000000000000000:ℚ) (7209973002818,7213551099545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29381401992442,29531864583989), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731)⟩,⟨powerIntervalFromScaled (216561881002557607/200000000000000000:ℚ) (11242169827725,11244169503429), powerIntervalFromScaled (285313939173907679/250000000000000000:ℚ) (12146479601741,12150067953816)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30458624598396,30619828512888), powerIntervalFromScaled (58303119043/34263296000:ℚ) (30698714718753,30862337731185)⟩,⟨powerIntervalFromScaled (293922535960596581/250000000000000000:ℚ) (12689657342168,12694249715248), powerIntervalFromScaled (1232412280116364279/1000000000000000000:ℚ) (13600831466749,13607186820193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26280034490022,26400653632230), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26502225577908,26624926876845)⟩,⟨powerIntervalFromScaled (189457783251246581/250000000000000000:ℚ) (6645042627275,6649163181540), powerIntervalFromScaled (808671194682364279/1000000000000000000:ℚ) (7312434827705,7315907192866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731), powerIntervalFromScaled (69117757721/41115955200:ℚ) (29920733156797,30076550381533)⟩,⟨powerIntervalFromScaled (273717482745621581/250000000000000000:ℚ) (11426935057370,11429250607145), powerIntervalFromScaled (1153833545151164279/1000000000000000000:ℚ) (12344001696016,12347950959860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (30698714718753,30862337731185), powerIntervalFromScaled (87779504533/51394944000:ℚ) (30939796723297,31105857872392)⟩,⟨powerIntervalFromScaled (148087488090046671/125000000000000000:ℚ) (12833031934826,12837895290486), powerIntervalFromScaled (620941324922264687/500000000000000000:ℚ) (13754923588822,13761586447649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26502225577908,26624926876845), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26725400978111,26850202628526)⟩,⟨powerIntervalFromScaled (95631373829484171/125000000000000000:ℚ) (6738563729842,6742599350686), powerIntervalFromScaled (408158562728964687/500000000000000000:ℚ) (7414568436364,7417933243718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (29920733156797,30076550381533), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157)⟩,⟨powerIntervalFromScaled (138362718565596671/125000000000000000:ℚ) (11612219599748,11614856476633), powerIntervalFromScaled (583191736110514687/500000000000000000:ℚ) (12542101151158,12546417212867)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (30939796723297,31105857872392), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31181871016608,31350389386349)⟩,⟨powerIntervalFromScaled (596825480039413331/500000000000000000:ℚ) (12975982567926,12981118531965), powerIntervalFromScaled (1251294568621994967/1000000000000000000:ℚ) (13908614815857,13915586997334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26725400978111,26850202628526), powerIntervalFromScaled (54812811033/34263296000:ℚ) (26949561121040,27076481365498)⟩,⟨powerIntervalFromScaled (386105692780113331/500000000000000000:ℚ) (6831728653860,6835677709096), powerIntervalFromScaled (823903766536894967/1000000000000000000:ℚ) (7516359181005,7519614670709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30465227599680,30626497923808)⟩,⟨powerIntervalFromScaled (559452377075113331/500000000000000000:ℚ) (11798009495647,11800973093261), powerIntervalFromScaled (1178905422367894967/1000000000000000000:ℚ) (12740763619306,12745452303557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31181871016608,31350389386349), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31424938001938,31595932721435)⟩,⟨powerIntervalFromScaled (1202543187205205501/1000000000000000000:ℚ) (13118495266380,13123905389491), powerIntervalFromScaled (25212957993146021/20000000000000000:ℚ) (14061890520936,14069173763338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (26949561121040,27076481365498), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27174706435587,27303763564320)⟩,⟨powerIntervalFromScaled (779312197648405501/1000000000000000000:ℚ) (6924523562171,6928384481792), powerIntervalFromScaled (16628619678916021/20000000000000000:ℚ) (7617792617054,7620937095191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30465227599680,30626497923808), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151)⟩,⟨powerIntervalFromScaled (1130878845512405501/1000000000000000000:ℚ) (11984290956194,11987586608903), powerIntervalFromScaled (23827985626578021/20000000000000000:ℚ) (12939974921220,12945041991426)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31424938001938,31595932721435), powerIntervalFromScaled (177507964877/102789888000:ℚ) (31668998081215,31842488324577)⟩,⟨powerIntervalFromScaled (605688232302909207/500000000000000000:ℚ) (13260556214015,13266241972288), powerIntervalFromScaled (253988501503174139/200000000000000000:ℚ) (14214736236561,14222332199664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27174706435587,27303763564320), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27400837349138,27532049699898)⟩,⟨powerIntervalFromScaled (393176653985359207/500000000000000000:ℚ) (7016934818201,7020706093897), powerIntervalFromScaled (167779729009594139/200000000000000000:ℚ) (7718854499102,7721886337205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31014890177820,31181712610334)⟩,⟨powerIntervalFromScaled (571411960692809207/500000000000000000:ℚ) (12171050358582,12174683341674), powerIntervalFromScaled (240772987218314139/200000000000000000:ℚ) (13139721042149,13145172200614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (31668998081215,31842488324577), powerIntervalFromScaled (89078808407/51394944000:ℚ) (31914051655059,32090056641258)⟩,⟨powerIntervalFromScaled (1220150671982654443/1000000000000000000:ℚ) (13402151751087,13408114546511), powerIntervalFromScaled (1279178258093858263/1000000000000000000:ℚ) (14367137652200,14375047917772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27400837349138,27532049699898), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27627954287584,27761340245493)⟩,⟨powerIntervalFromScaled (793334598774954443/1000000000000000000:ℚ) (7108948981941,7112629166612), powerIntervalFromScaled (846306618517358263/1000000000000000000:ℚ) (7819530776990,7822448411566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31014890177820,31181712610334), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007)⟩,⟨powerIntervalFromScaled (1154739881643154443/1000000000000000000:ℚ) (12358274241966,12362249771824), powerIntervalFromScaled (1216302274868758263/1000000000000000000:ℚ) (13339988127825,13345829015909)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (31914051655059,32090056641258), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32160099122783,32338638115531)⟩,⟨powerIntervalFromScaled (245773138042440761/200000000000000000:ℚ) (13543268371893,13549509532860), powerIntervalFromScaled (1288355018594176379/1000000000000000000:ℚ) (14519080611924,14527306684213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27627954287584,27761340245493), powerIntervalFromScaled (167037040847/102789888000:ℚ) (27856057675336,27991635672742)⟩,⟨powerIntervalFromScaled (160051190692940761/200000000000000000:ℚ) (7200552806091,7204140513361), powerIntervalFromScaled (853654774315276379/1000000000000000000:ℚ) (7919807592084,7922609524131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31569725711298,31742199800342)⟩,⟨powerIntervalFromScaled (233325325447300761/200000000000000000:ℚ) (12545949303519,12550272537800), powerIntervalFromScaled (1228711187075276379/1000000000000000000:ℚ) (13540762480632,13546998678911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32160099122783,32338638115531), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32407140882410,32588233190022)⟩,⟨powerIntervalFromScaled (618760700661389277/500000000000000000:ℚ) (13683892722429,13690413504235), powerIntervalFromScaled (324368164375609457/250000000000000000:ℚ) (14670551112105,14679094418334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (27856057675336,27991635672742), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28085147935330,28222936451658)⟩,⟨powerIntervalFromScaled (403558628289039277/500000000000000000:ℚ) (7291733232355,7295227136080), powerIntervalFromScaled (215235745916509457/250000000000000000:ℚ) (8019671273660,8022356068184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31569725711298,31742199800342), powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052)⟩,⟨powerIntervalFromScaled (589242030087139277/500000000000000000:ℚ) (12734062394630,12738738432443), powerIntervalFromScaled (310272890826359457/250000000000000000:ℚ) (13742030555922,13748667584351)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32407140882410,32588233190022), powerIntervalFromScaled (1440852581/822319104:ℚ) (32655177330675,32838842305950)⟩,⟨powerIntervalFromScaled (1246117688475012009/1000000000000000000:ℚ) (13824011598159,13830813183508), powerIntervalFromScaled (130653104456358253/100000000000000000:ℚ) (14821535299193,14830397190052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28085147935330,28222936451658), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28315225489041,28455243050652)⟩,⟨powerIntervalFromScaled (813918393767012009/1000000000000000000:ℚ) (7382477387881,7385876221654), powerIntervalFromScaled (86817111903378253/100000000000000000:ℚ) (8119108335448,8121674620977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32129738984124,32307964813411)⟩,⟨powerIntervalFromScaled (1190312083502512009/1000000000000000000:ℚ) (12922600517257,12927634399339), powerIntervalFromScaled (125344329530968253/100000000000000000:ℚ) (13943778958438,13950822276523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (32655177330675,32838842305950), powerIntervalFromScaled (30126037427/17131648000:ℚ) (32904208863038,33090465903125)⟩,⟨powerIntervalFromScaled (10037235487524159/8000000000000000:ℚ) (13963611941816,13970695441327), powerIntervalFromScaled (657765025379674639/500000000000000000:ℚ) (14972019467557,14981201217699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28315225489041,28455243050652), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28546290756493,28688555936539)⟩,⟨powerIntervalFromScaled (6565274014216959/8000000000000000:ℚ) (7472772581839,7476075138496), powerIntervalFromScaled (437669527050374639/500000000000000000:ℚ) (8218105472308,8220551940402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32129738984124,32307964813411), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272)⟩,⟨powerIntervalFromScaled (9616884810283359/8000000000000000:ℚ) (13111550820409,13116947529309), powerIntervalFromScaled (632883137987024639/500000000000000000:ℚ) (14145994438911,14153449445871)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (32904208863038,33090465903125), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33405258755572,33596758293510)⟩,⟨powerIntervalFromScaled (62327307663585769/50000000000000000:ℚ) (13831007506688,13837823168945), powerIntervalFromScaled (1349834935640230403/1000000000000000000:ℚ) (15550122246270,15560553986784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28546290756493,28688555936539), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29011386105530,29158202428357)⟩,⟨powerIntervalFromScaled (40537717130860769/50000000000000000:ℚ) (7340216154740,7343659475876), powerIntervalFromScaled (905979349124930403/1000000000000000000:ℚ) (8645601567609,8647510157119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927)⟩,⟨powerIntervalFromScaled (59864707138775769/50000000000000000:ℚ) (13034310278342,13039558163937), powerIntervalFromScaled (1306811085481930403/1000000000000000000:ℚ) (14826210880767,14835082674848)⟩⟩])

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33405258755572,33596758293510), powerIntervalFromScaled (18335483231/10278988800:ℚ) (33910293698495,34107113851969)⟩,⟨powerIntervalFromScaled (315750459424096963/250000000000000000:ℚ) (14100549895268,14107911996500), powerIntervalFromScaled (341934525329284343/250000000000000000:ℚ) (15854599577633,15865702901120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29011386105530,29158202428357), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29480437314020,29631879630187)⟩,⟨powerIntervalFromScaled (205903643173046963/250000000000000000:ℚ) (7512470861991,7515730566083), powerIntervalFromScaled (230053669784734343/250000000000000000:ℚ) (8846571931069,8848216493558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150)⟩,⟨powerIntervalFromScaled (305105928846021963/250000000000000000:ℚ) (13406565772198,13412537240546), powerIntervalFromScaled (332894238558809343/250000000000000000:ℚ) (15241566495208,15251326917486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (33910293698495,34107113851969), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34419316810419,34621536047437)⟩,⟨powerIntervalFromScaled (1279216957615016383/1000000000000000000:ℚ) (14367777337848,14375688927869), powerIntervalFromScaled (346350475320582749/250000000000000000:ℚ) (16156854251469,16168633061005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29480437314020,29631879630187), powerIntervalFromScaled (4322097707/2569747200:ℚ) (29953447690992,30109591220324)⟩,⟨powerIntervalFromScaled (836231319167516383/1000000000000000000:ℚ) (7682707699691,7685780057402), powerIntervalFromScaled (233551854642757749/250000000000000000:ℚ) (9045558831140,9046935158000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536)⟩,⟨powerIntervalFromScaled (1243433172975916383/1000000000000000000:ℚ) (13780205065790,13786918627882), powerIntervalFromScaled (339056601848057749/250000000000000000:ℚ) (15658604093836,15669274080144)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34419316810419,34621536047437), powerIntervalFromScaled (92976720029/51394944000:ℚ) (34932331190350,35140028327285)⟩,⟨powerIntervalFromScaled (1295190642245339583/1000000000000000000:ℚ) (14632592943894,14641056527506), powerIntervalFromScaled (1402825353635164861/1000000000000000000:ℚ) (16456782531117,16469240137895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (29953447690992,30109591220324), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30430420523252,30591340852632)⟩,⟨powerIntervalFromScaled (848603730302639583/1000000000000000000:ℚ) (7850834221827,7853715945497), powerIntervalFromScaled (947956606169864861/1000000000000000000:ℚ) (9242463121985,9243567493124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536), powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706)⟩,⟨powerIntervalFromScaled (1266321799124139583/1000000000000000000:ℚ) (14155132326380,14162606041474), powerIntervalFromScaled (1380758633177264861/1000000000000000000:ℚ) (16077223669647,16088823676973)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (34932331190350,35140028327285), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35449339917945,35662594117604)⟩,⟨powerIntervalFromScaled (655461018130270211/500000000000000000:ℚ) (14894901952458,14903919497574), powerIntervalFromScaled (710003746995055947/500000000000000000:ℚ) (16754282816658,16767421947966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30430420523252,30591340852632), powerIntervalFromScaled (43870629007/25697472000:ℚ) (30911359075692,31077132156890)⟩,⟨powerIntervalFromScaled (430365484775370211/500000000000000000:ℚ) (8016760559622,8019448795107), powerIntervalFromScaled (480730648959355947/500000000000000000:ℚ) (9437188203257,9438017379043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875)⟩,⟨powerIntervalFromScaled (644544445728220211/500000000000000000:ℚ) (14531253719490,14539505198107), powerIntervalFromScaled (702586417908605947/500000000000000000:ℚ) (16497327192684,16509877202008)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35449339917945,35662594117604), powerIntervalFromScaled (31425341301/17131648000:ℚ) (35970346053769,36189236823479)⟩,⟨powerIntervalFromScaled (41450321852449729/31250000000000000:ℚ) (15154611678867,15164184624650), powerIntervalFromScaled (1436947374893407459/1000000000000000000:ℚ) (17049255592233,17063078399443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (30911359075692,31077132156890), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31396266591598,31566968739125)⟩,⟨powerIntervalFromScaled (1704320732525569/1953125000000000:ℚ) (8180399342712,8182891661183), powerIntervalFromScaled (974720566458007459/1000000000000000000:ℚ) (9629639944351,9630191157507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391)⟩,⟨powerIntervalFromScaled (40991680036549729/31250000000000000:ℚ) (14908477326455,14917523733397), powerIntervalFromScaled (1429468234984607459/1000000000000000000:ℚ) (16918818530935,16932338050096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (35970346053769,36189236823479), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (670827302688337231/500000000000000000:ℚ) (15411631464486,15421760729488), powerIntervalFromScaled (1453644065268910241/1000000000000000000:ℚ) (17341603376311,17356111442888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31396266591598,31566968739125), powerIntervalFromScaled (927505853/535364000:ℚ) (31885146292956,32060854181947)⟩,⟨powerIntervalFromScaled (442123329579787231/500000000000000000:ℚ) (8341665625877,8343960015568), powerIntervalFromScaled (987733500536510241/1000000000000000000:ℚ) (9819726613781,9819997561234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (667127866284537231/500000000000000000:ℚ) (15286713067416,15296571124802), powerIntervalFromScaled (1453644065268910241/1000000000000000000:ℚ) (17341603376311,17356111442888)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T5Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T5Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T5Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T5Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T5Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T5Pack4Fast.wy smallRowParametersB1T5Pack4Fast.wz smallRowParametersB1T5Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6218567273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3338167273129/8000000000000:ℚ)):ℝ)*|v|^p+(((196421/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5627757273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5188493273129/8000000000000:ℚ)):ℝ)*|v|^p+(((10951/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6131363273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4400299273129/8000000000000:ℚ)):ℝ)*|v|^p+(((5179/62500:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB1T3Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB1T4Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB1T5Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
