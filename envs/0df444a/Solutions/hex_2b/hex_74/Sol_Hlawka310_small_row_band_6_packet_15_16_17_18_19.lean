-- Prove2me | solution 1 for Hlawka310.small_row_band_6_packet_15_16_17_18_19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:28:26.216439+00:00
-- url     : https://prove2.me/submissions/e31b809e-43a9-499c-9ae4-3e8f07a0c640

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

def smallRowParametersB6T15Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(409375663/642436800:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7543107273129/8000000000000:ℚ),(3509723273129/8000000000000:ℚ),(11783/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (943419449/6424368000:ℚ) (155638659098,158653163542)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (195313779517235673/200000000000000000:ℚ) (9659078757606,9659567369815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (195313779517235673/200000000000000000:ℚ) (9659078757606,9659567369815)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (943419449/6424368000:ℚ) (155638659098,158653163542), powerIntervalFromScaled (3565897591/17131648000:ℚ) (331789242701,337037794302)⟩,⟨powerIntervalFromScaled (841658515010988151/1000000000000000000:ℚ) (7770994935422,7773853395794), powerIntervalFromScaled (115572284223559323/125000000000000000:ℚ) (8916139833057,8917631641541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (422739905126,428948057348), powerIntervalFromScaled (7463809213/25697472000:ℚ) (683694644412,692199811472)⟩,⟨powerIntervalFromScaled (806142313293988151/1000000000000000000:ℚ) (7295982919371,7299338033739), powerIntervalFromScaled (112233518648209323/125000000000000000:ℚ) (8541845591754,8543809101501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136), powerIntervalFromScaled (257351689/1070728000:ℚ) (453356516732,459866087706)⟩,⟨powerIntervalFromScaled (829375685670588151/1000000000000000000:ℚ) (7605646918288,7608683195798), powerIntervalFromScaled (114654458490859323/125000000000000000:ℚ) (8812740798317,8814365244161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (3565897591/17131648000:ℚ) (331789242701,337037794302), powerIntervalFromScaled (6924014977/25697472000:ℚ) (580917802269,588586110944)⟩,⟨powerIntervalFromScaled (879726684445609201/1000000000000000000:ℚ) (8290540440353,8292807312470), powerIntervalFromScaled (192056957533491719/200000000000000000:ℚ) (9424361221482,9425176084036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (683694644412,692199811472), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722)⟩,⟨powerIntervalFromScaled (836194150867809201/1000000000000000000:ℚ) (7697296251886,7700234608325), powerIntervalFromScaled (185018849499271719/200000000000000000:ℚ) (8923420148286,8924902551738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (453356516732,459866087706), powerIntervalFromScaled (5106487/16730125:ℚ) (761433547528,770523301416)⟩,⟨powerIntervalFromScaled (861532965398409201/1000000000000000000:ℚ) (8040909732450,8043466959566), powerIntervalFromScaled (189625612052871719/200000000000000000:ℚ) (9250331095267,9251382369740)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (6924014977/25697472000:ℚ) (580917802269,588586110944), powerIntervalFromScaled (10282132363/34263296000:ℚ) (733907444705,742794625361)⟩,⟨powerIntervalFromScaled (917861241082682913/1000000000000000000:ℚ) (8821535275946,8823148508944), powerIntervalFromScaled (958466917622979593/1000000000000000000:ℚ) (9398272210100,9399122813720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1013165235784,1023911446722), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1204279097207,1216083591860)⟩,⟨powerIntervalFromScaled (870532344432782913/1000000000000000000:ℚ) (8164085724576,8166501070406), powerIntervalFromScaled (915242174271479593/1000000000000000000:ℚ) (8784734247891,8786394316499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (761433547528,770523301416), powerIntervalFromScaled (144618763/428291200:ℚ) (948011304696,958359961184)⟩,⟨powerIntervalFromScaled (896304707500382913/1000000000000000000:ℚ) (8520094601867,8522084798575), powerIntervalFromScaled (940415343097079593/1000000000000000000:ℚ) (9140452965518,9141651054276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (10282132363/34263296000:ℚ) (733907444705,742794625361), powerIntervalFromScaled (3399673427/10278988800:ℚ) (906330036227,916413556097)⟩,⟨powerIntervalFromScaled (461862139184690517/500000000000000000:ℚ) (8904094212522,8905601563053), powerIntervalFromScaled (120491417199289613/125000000000000000:ℚ) (9476763322105,9477506078052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1204279097207,1216083591860), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665)⟩,⟨powerIntervalFromScaled (436377466106290517/500000000000000000:ℚ) (8194597773691,8196977554033), powerIntervalFromScaled (114611771543014613/125000000000000000:ℚ) (8807941131933,8809571691900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (948011304696,958359961184), powerIntervalFromScaled (396278647/1070728000:ℚ) (1156798403074,1168354041826)⟩,⟨powerIntervalFromScaled (449265114898240517/500000000000000000:ℚ) (8551061910081,8553014087698), powerIntervalFromScaled (117815118949402113/125000000000000000:ℚ) (9170408971667,9171567224305)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (3399673427/10278988800:ℚ) (906330036227,916413556097), powerIntervalFromScaled (37147071451/102789888000:ℚ) (1098509933808,1109747682385)⟩,⟨powerIntervalFromScaled (462645030929571109/500000000000000000:ℚ) (8926183553130,8927662384428), powerIntervalFromScaled (96515838183326269/100000000000000000:ℚ) (9494417008651,9495135377539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1413305843353,1426107017665), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023)⟩,⟨powerIntervalFromScaled (435422725197671109/500000000000000000:ℚ) (8168381914461,8170792262595), powerIntervalFromScaled (91446080112066269/100000000000000000:ℚ) (8773764451394,8775438437548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1156798403074,1168354041826), powerIntervalFromScaled (862020773/2141456000:ℚ) (1388144287346,1400833517243)⟩,⟨powerIntervalFromScaled (448090739186671109/500000000000000000:ℚ) (8518380953858,8520373249659), powerIntervalFromScaled (94011154514856269/100000000000000000:ℚ) (9136133463303,9137337284440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (37147071451/102789888000:ℚ) (1098509933808,1109747682385), powerIntervalFromScaled (1679058693/4282912000:ℚ) (1310747374050,1323078855952)⟩,⟨powerIntervalFromScaled (184513129715227291/200000000000000000:ℚ) (8887759959887,8889288348021), powerIntervalFromScaled (962156401183430903/1000000000000000000:ℚ) (9451245426799,9452023348868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1640471660822,1654193797023), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531)⟩,⟨powerIntervalFromScaled (172963833343647291/200000000000000000:ℚ) (8085819811156,8088325624398), powerIntervalFromScaled (907960228482030903/1000000000000000000:ℚ) (8682670470370,8684459254764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1388144287346,1400833517243), powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245)⟩,⟨powerIntervalFromScaled (177852647069367291/200000000000000000:ℚ) (8422349744321,8424458865848), powerIntervalFromScaled (933192965829630903/1000000000000000000:ℚ) (9037937902578,9039271233214)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (1679058693/4282912000:ℚ) (1310747374050,1323078855952), powerIntervalFromScaled (43447745813/102789888000:ℚ) (1543322109245,1556669474719)⟩,⟨powerIntervalFromScaled (183112629377348469/200000000000000000:ℚ) (8789241679733,8790896023910), powerIntervalFromScaled (954940126845670461/1000000000000000000:ℚ) (9347723089763,9348642643559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1885989739565,1900543674531), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363)⟩,⟨powerIntervalFromScaled (170939108144468469/200000000000000000:ℚ) (7947721848403,7950384590695), powerIntervalFromScaled (897415890294170461/1000000000000000000:ℚ) (8535551849537,8537523089574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1919790637543,1934447051301)⟩,⟨powerIntervalFromScaled (175557077845708469/200000000000000000:ℚ) (8263789564500,8266088081263), powerIntervalFromScaled (921777485728870461/1000000000000000000:ℚ) (8876653940674,8878196607774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (43447745813/102789888000:ℚ) (1543322109245,1556669474719), powerIntervalFromScaled (23299041497/51394944000:ℚ) (1796496259108,1810765204844)⟩,⟨powerIntervalFromScaled (904300116634963691/1000000000000000000:ℚ) (8631513072657,8633365717067), powerIntervalFromScaled (11794140945431213/12500000000000000:ℚ) (9184793626273,9185932699221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2150061814518,2165345536363), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854)⟩,⟨powerIntervalFromScaled (840498774533963691/1000000000000000000:ℚ) (7755334772696,7758210295625), powerIntervalFromScaled (11035716313839963/12500000000000000:ℚ) (8333737703651,8335953210794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1919790637543,1934447051301), powerIntervalFromScaled (107041121/214145600:ℚ) (2220680301457,2236132971341)⟩,⟨powerIntervalFromScaled (861763339985263691/1000000000000000000:ℚ) (8044055510427,8046609148077), powerIntervalFromScaled (11323555285058713/12500000000000000:ℚ) (8653645183026,8655470253866)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (23299041497/51394944000:ℚ) (1796496259108,1810765204844), powerIntervalFromScaled (13224689339/25697472000:ℚ) (2365616374906,2381383646829)⟩,⟨powerIntervalFromScaled (171844326133006097/200000000000000000:ℚ) (8009369888227,8011963004448), powerIntervalFromScaled (233916776252952149/250000000000000000:ℚ) (9073014841090,9074302086490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2432879441393,2448778625854), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699)⟩,⟨powerIntervalFromScaled (158027735175606097/200000000000000000:ℚ) (7085063489047,7088624855114), powerIntervalFromScaled (218007196695827149/250000000000000000:ℚ) (8184625168978,8187016591834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2220680301457,2236132971341), powerIntervalFromScaled (151167271/267682000:ℚ) (2893941658621,2910525345189)⟩,⟨powerIntervalFromScaled (161261492165806097/200000000000000000:ℚ) (7298169664221,7301522593260), powerIntervalFromScaled (223312175194227149/250000000000000000:ℚ) (8477629393026,8479671458330)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (13224689339/25697472000:ℚ) (2365616374906,2381383646829), powerIntervalFromScaled (409375663/642436800:ℚ) (3761081936458,3778068942298)⟩,⟨powerIntervalFromScaled (737249848007227943/1000000000000000000:ℚ) (6402140444782,6406305381623), powerIntervalFromScaled (445564181254812769/500000000000000000:ℚ) (8448205392808,8450283216067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3055472924380,3072213194699), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (411071353781112769/500000000000000000:ℚ) (7508806568484,7511944564752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2893941658621,2910525345189), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (419147917069062769/500000000000000000:ℚ) (7725615659356,7728523436057)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T15Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/642436800:ℚ) (3761081936458,3778068942298), powerIntervalFromScaled (11337850441/12848736000:ℚ) (7622625617199,7632167391039)⟩,⟨powerIntervalFromScaled (3644732608961/10000000000000:ℚ) (2284194667296,2289118558756), powerIntervalFromScaled (161608342399111531/200000000000000000:ℚ) (7321145678624,7324475588880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213)⟩,⟨powerIntervalFromScaled (2819805520787/10000000000000:ℚ) (1569245847831,1573489789420), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274)⟩,⟨powerIntervalFromScaled (1122262710363/5000000000000:ℚ) (1123878123120,1127466310720), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (11337850441/12848736000:ℚ) (7622625617199,7632167391039), powerIntervalFromScaled (2414697937/2141456000:ℚ) (12961399479431,12976973944320)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (617755143838911849/1000000000000000000:ℚ) (4942789293763,4947871182570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8450535750658,8457094479213), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534964130493011849/1000000000000000000:ℚ) (4004506884505,4009854883293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (477205713553111849/1000000000000000000:ℚ) (3388115785664,3393467665299)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/2141456000:ℚ) (12961399479431,12976973944320), powerIntervalFromScaled (17638524803/12848736000:ℚ) (19825310834537,19888224961025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (122109549064295673/200000000000000000:ℚ) (4858651593792,4863768753198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131164183112155673/200000000000000000:ℚ) (5394654377680,5399511977000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187808280209695673/200000000000000000:ℚ) (9120922939591,9122146922817)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (17638524803/12848736000:ℚ) (19825310834537,19888224961025), powerIntervalFromScaled (12809128929/8565824000:ℚ) (23848494732141,23944649098376)⟩,⟨powerIntervalFromScaled (970406728583411/100000000000000000:ℚ) (11349793642,11462589481), powerIntervalFromScaled (132545042565059511/200000000000000000:ℚ) (5477943113403,5482753206387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20274507266053,20340956663418), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852)⟩,⟨powerIntervalFromScaled (5462371043743411/100000000000000000:ℚ) (142178999953,143063621450), powerIntervalFromScaled (137532472414579511/200000000000000000:ℚ) (5782105622816,5786726754488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295), powerIntervalFromScaled (429021187/267682000:ℚ) (27701078293551,27832054776477)⟩,⟨powerIntervalFromScaled (33553186092723411/100000000000000000:ℚ) (2023792883448,2028513475697), powerIntervalFromScaled (210293156127079511/200000000000000000:ℚ) (10760661954036,10761814144227)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (12809128929/8565824000:ℚ) (23848494732141,23944649098376), powerIntervalFromScaled (16001022151/10278988800:ℚ) (26010352655853,26125716741571)⟩,⟨powerIntervalFromScaled (138103816441492527/500000000000000000:ℚ) (1522469106783,1526653914927), powerIntervalFromScaled (32043621404283587/50000000000000000:ℚ) (5215716642962,5220669927982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24095714350578,24194020590852), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854)⟩,⟨powerIntervalFromScaled (150464797363342527/500000000000000000:ℚ) (1725891401950,1730318872385), powerIntervalFromScaled (32696103835698587/50000000000000000:ℚ) (5371818985255,5376689283299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27701078293551,27832054776477), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30180027976097,30334759929480)⟩,⟨powerIntervalFromScaled (330732994511992527/500000000000000000:ℚ) (5462722605080,5467541518216), powerIntervalFromScaled (53088837343828587/50000000000000000:ℚ) (10915159364784,10916555372368)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16001022151/10278988800:ℚ) (26010352655853,26125716741571), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (172827632792537231/500000000000000000:ℚ) (2113742382317,2118538429483), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26139672708299,26256213227854), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (179293635414837231/500000000000000000:ℚ) (2230430984937,2235316624517), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30180027976097,30334759929480), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (381311398804737231/500000000000000000:ℚ) (6727033223613,6730923600600), powerIntervalFromScaled (296848380684522973/250000000000000000:ℚ) (12851981804314,12856692225160)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB6T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T15Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T15Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (380041987/755808000:ℚ) (2249477261081,2264995828443)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85046753483119511/200000000000000000:ℚ) (2862174737692,2867401154235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (221487453/428291200:ℚ) (2390747178677,2406564755804)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85046753483119511/200000000000000000:ℚ) (2862174737692,2867401154235)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (380041987/755808000:ℚ) (2249477261081,2264995828443), powerIntervalFromScaled (4989435291/8565824000:ℚ) (3095013000485,3111785516733)⟩,⟨powerIntervalFromScaled (42144301328272221/200000000000000000:ℚ) (1024733924595,1028144036551), powerIntervalFromScaled (9921310052495139/20000000000000000:ℚ) (3585790166858,3591157314316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1388855190241,1401547611766), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577)⟩,⟨powerIntervalFromScaled (61644505091392221/200000000000000000:ℚ) (1787423695292,1791917469290), powerIntervalFromScaled (11642554194175139/20000000000000000:ℚ) (4531379501477,4536613305049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2390747178677,2406564755804), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3347919433424,3364844316721)⟩,⟨powerIntervalFromScaled (37083125328512221/200000000000000000:ℚ) (849816562934,852877346185), powerIntervalFromScaled (9638770217303139/20000000000000000:ℚ) (3437387535297,3442744757211)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (4989435291/8565824000:ℚ) (3095013000485,3111785516733), powerIntervalFromScaled (31983490061/51394944000:ℚ) (3572661237882,3589647335899)⟩,⟨powerIntervalFromScaled (36013260069854209/100000000000000000:ℚ) (2244507045937,2249402881308), powerIntervalFromScaled (494628114630559183/1000000000000000000:ℚ) (3570600031483,3575966580879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2121562803078,2136775328577), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2551120812463,2567231212109)⟩,⟨powerIntervalFromScaled (46237421307754209/100000000000000000:ℚ) (3235177042217,3240505613320), powerIntervalFromScaled (591973134371259183/1000000000000000000:ℚ) (4643936317453,4649133770760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3347919433424,3364844316721), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3892078944304,3909040810387)⟩,⟨powerIntervalFromScaled (32819325324974209/100000000000000000:ℚ) (1959366134524,1964029109414), powerIntervalFromScaled (469337471336659183/1000000000000000000:ℚ) (3306701995386,3312042750291)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (31983490061/51394944000:ℚ) (3572661237882,3589647335899), powerIntervalFromScaled (4253796047/6424368000:ℚ) (4087458622449,4104345449203)⟩,⟨powerIntervalFromScaled (195913926119628563/500000000000000000:ℚ) (2539297001137,2544377923254), powerIntervalFromScaled (103967825086155673/200000000000000000:ℚ) (3839961028406,3845324559767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2551120812463,2567231212109), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (249112905045228563/500000000000000000:ℚ) (3608658366972,3614026237932), powerIntervalFromScaled (124398633594535673/200000000000000000:ℚ) (4992476064691,4997536141959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3892078944304,3909040810387), powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277)⟩,⟨powerIntervalFromScaled (176267833365928563/500000000000000000:ℚ) (2175578959159,2180423622902), powerIntervalFromScaled (97579470957715673/200000000000000000:ℚ) (3499742451775,3505104959672)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/6424368000:ℚ) (4087458622449,4104345449203), powerIntervalFromScaled (70107615067/102789888000:ℚ) (4358912160329,4375623733682)⟩,⟨powerIntervalFromScaled (437799921072988151/1000000000000000000:ℚ) (2986755034186,2992023029143), powerIntervalFromScaled (250553403080295103/500000000000000000:ℚ) (3639226990162,3644595498411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3276216460091,3293107393508)⟩,⟨powerIntervalFromScaled (546051555090388151/1000000000000000000:ℚ) (4126506746618,4131836840358), powerIntervalFromScaled (303743671080245103/500000000000000000:ℚ) (4823063605801,4828195046653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4791763562451,4808036459273)⟩,⟨powerIntervalFromScaled (394558648513888151/1000000000000000000:ℚ) (2565229241226,2570323965841), powerIntervalFromScaled (230893338137895103/500000000000000000:ℚ) (3229164681054,3234492123603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (70107615067/102789888000:ℚ) (4358912160329,4375623733682), powerIntervalFromScaled (12025748897/17131648000:ℚ) (4639799201873,4656247489846)⟩,⟨powerIntervalFromScaled (110642782099500783/250000000000000000:ℚ) (3034494509940,3039776411193), powerIntervalFromScaled (63031365458171823/125000000000000000:ℚ) (3672680412008,3678049188665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3276216460091,3293107393508), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007)⟩,⟨powerIntervalFromScaled (138131022245475783/250000000000000000:ℚ) (4198260407439,4203577503962), powerIntervalFromScaled (76565061711146823/125000000000000000:ℚ) (4881635596728,4886743330534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4791763562451,4808036459273), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5114155447998,5129983641022)⟩,⟨powerIntervalFromScaled (98799378320100783/250000000000000000:ℚ) (2571308065437,2576405970038), powerIntervalFromScaled (57620722931646823/125000000000000000:ℚ) (3220770278672,3226096118226)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (12025748897/17131648000:ℚ) (4639799201873,4656247489846), powerIntervalFromScaled (74201371697/102789888000:ℚ) (4930166016854,4946259853179)⟩,⟨powerIntervalFromScaled (443959310222109201/1000000000000000000:ℚ) (3048429222037,3053714975069), powerIntervalFromScaled (504022422071764319/1000000000000000000:ℚ) (3670245891489,3675614663655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3539736578648,3556717884007), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107)⟩,⟨powerIntervalFromScaled (555459342629309201/1000000000000000000:ℚ) (4230928994825,4236239579637), powerIntervalFromScaled (614028684394264319/1000000000000000000:ℚ) (4899230289181,4904330700871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5114155447998,5129983641022), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5447893314474,5463162651221)⟩,⟨powerIntervalFromScaled (392269030417909201/1000000000000000000:ℚ) (2543480876191,2548564051225), powerIntervalFromScaled (456586797459264319/1000000000000000000:ℚ) (3176108063660,3181424835911)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (74201371697/102789888000:ℚ) (4930166016854,4946259853179), powerIntervalFromScaled (50149873903/68526592000:ℚ) (5078918502646,5094799963092)⟩,⟨powerIntervalFromScaled (228538701428999379/500000000000000000:ℚ) (3181102029446,3186419860823), powerIntervalFromScaled (9760286040617881/20000000000000000:ℚ) (3500969763926,3506332359511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3814280238149,3831259529107), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3955706188986,3972648471649)⟩,⟨powerIntervalFromScaled (284646276001149379/500000000000000000:ℚ) (4385962368326,4391237084297), powerIntervalFromScaled (11992057598027881/20000000000000000:ℚ) (4731761378522,4736927701288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5447893314474,5463162651221), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5619034648386,5633980542126)⟩,⟨powerIntervalFromScaled (201579672477299379/500000000000000000:ℚ) (2647445748344,2652581722339), powerIntervalFromScaled (8724831445377881/20000000000000000:ℚ) (2971214579820,2976477808618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (50149873903/68526592000:ℚ) (5078918502646,5094799963092), powerIntervalFromScaled (19062062503/25697472000:ℚ) (5230057797865,5245702942997)⟩,⟨powerIntervalFromScaled (455075503416591451/1000000000000000000:ℚ) (3160739929556,3166053370581), powerIntervalFromScaled (97114372334591719/200000000000000000:ℚ) (3475365681209,3480726317136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3955706188986,3972648471649), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688)⟩,⟨powerIntervalFromScaled (567966526547491451/1000000000000000000:ℚ) (4371024787496,4376303311855), powerIntervalFromScaled (119578618607791719/200000000000000000:ℚ) (4712034992692,4717208516205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5619034648386,5633980542126), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5793033498416,5807625971451)⟩,⟨powerIntervalFromScaled (398883200571191451/1000000000000000000:ℚ) (2606466273424,2611582160354), powerIntervalFromScaled (86312049419791719/200000000000000000:ℚ) (2924685241558,2929933488632)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (19062062503/25697472000:ℚ) (5230057797865,5245702942997), powerIntervalFromScaled (154543378339/205579776000:ℚ) (5383589392099,5398973907401)⟩,⟨powerIntervalFromScaled (452243312878682913/1000000000000000000:ℚ) (3132003401792,3137310320966), powerIntervalFromScaled (482299108143350771/1000000000000000000:ℚ) (3441150826673,3446508414091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4099912148653,4116792711688), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4246905926622,4263699533383)⟩,⟨powerIntervalFromScaled (565770750280482913/1000000000000000000:ℚ) (4346325021071,4351609679323), powerIntervalFromScaled (595313673064550771/1000000000000000000:ℚ) (4682324756909,4687508898223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5793033498416,5807625971451), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5969896699811,5984105304435)⟩,⟨powerIntervalFromScaled (393730173175282913/1000000000000000000:ℚ) (2557353048945,2562443622062), powerIntervalFromScaled (426001538088250771/1000000000000000000:ℚ) (2869738095830,2874967258780)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (154543378339/205579776000:ℚ) (5383589392099,5398973907401), powerIntervalFromScaled (26098376109/34263296000:ℚ) (5539518714112,5554617913463)⟩,⟨powerIntervalFromScaled (224292095102162257/500000000000000000:ℚ) (3094999712689,3100297666771), powerIntervalFromScaled (478199758639979593/1000000000000000000:ℚ) (3398445809094,3403798894838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4246905926622,4263699533383), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430)⟩,⟨powerIntervalFromScaled (281354184703812257/500000000000000000:ℚ) (4311951088326,4317243942099), powerIntervalFromScaled (591868105187679593/1000000000000000000:ℚ) (4642730976974,4647928840787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5969896699811,5984105304435), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6149631009097,6163424832132)⟩,⟨powerIntervalFromScaled (193851749168712257/500000000000000000:ℚ) (2500289694035,2505349125364), powerIntervalFromScaled (419569027868779593/1000000000000000000:ℚ) (2806566751655,2811772075518)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (26098376109/34263296000:ℚ) (5539518714112,5554617913463), powerIntervalFromScaled (158637134969/205579776000:ℚ) (5697851133314,5712639962386)⟩,⟨powerIntervalFromScaled (222050818870240517/500000000000000000:ℚ) (3049859061840,3055145204840), powerIntervalFromScaled (473277693371254017/1000000000000000000:ℚ) (3347393688618,3352740364822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4396695226991,4413376121430), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4549287651568,4565829563991)⟩,⟨powerIntervalFromScaled (279391338789990517/500000000000000000:ℚ) (4268013401173,4273316148525), powerIntervalFromScaled (587560042083354017/1000000000000000000:ℚ) (4593376034130,4598590313749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6149631009097,6163424832132), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6332243106048,6345590773273)⟩,⟨powerIntervalFromScaled (190403278325890517/500000000000000000:ℚ) (2435488549581,2440510309397), powerIntervalFromScaled (412266463872754017/1000000000000000000:ℚ) (2735392669283,2740568646232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (158637134969/205579776000:ℚ) (5697851133314,5712639962386), powerIntervalFromScaled (40171003321/51394944000:ℚ) (5858591961164,5873045000753)⟩,⟨powerIntervalFromScaled (438799312331176577/1000000000000000000:ℚ) (2996734841062,3002005834529), powerIntervalFromScaled (58442121091677113/125000000000000000:ℚ) (3288160241482,3293498056577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4549287651568,4565829563991), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487)⟩,⟨powerIntervalFromScaled (553997126857776577/1000000000000000000:ℚ) (4214644908040,4219958784851), powerIntervalFromScaled (72799164613502113/125000000000000000:ℚ) (4534404542024,4539637421510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6332243106048,6345590773273), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6517739595583,6530609276067)⟩,⟨powerIntervalFromScaled (373042884799776577/1000000000000000000:ℚ) (2363191566040,2368168323990), powerIntervalFromScaled (50512221432502113/125000000000000000:ℚ) (2656465981838,2661606252533)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (40171003321/51394944000:ℚ) (5858591961164,5873045000753), powerIntervalFromScaled (82388884957/102789888000:ℚ) (6187319807052,6201023566759)⟩,⟨powerIntervalFromScaled (208081236710871109/500000000000000000:ℚ) (2773292949467,2778484885578), powerIntervalFromScaled (46993218933956269/100000000000000000:ℚ) (3312833705080,3318175398764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4704690702816,4721066855487), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204)⟩,⟨powerIntervalFromScaled (266136389538621109/500000000000000000:ℚ) (3975067982548,3980419496367), powerIntervalFromScaled (58532231517436269/100000000000000000:ℚ) (4567805673176,4573028154171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6517739595583,6530609276067), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6897411808689,6909228217145)⟩,⟨powerIntervalFromScaled (172671004191571109/500000000000000000:ℚ) (2110940485477,2115734267809), powerIntervalFromScaled (40401742589766269/100000000000000000:ℚ) (2655693313635,2660833218030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (82388884957/102789888000:ℚ) (6187319807052,6201023566759), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6525743635087,6538592139657)⟩,⟨powerIntervalFromScaled (80202864041127291/200000000000000000:ℚ) (2626864095114,2631990097111), powerIntervalFromScaled (453275413859030903/1000000000000000000:ℚ) (3142465887296,3147775225303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5023958215258,5039920510204), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925)⟩,⟨powerIntervalFromScaled (103574881535767291/200000000000000000:ℚ) (3818747594491,3824112389231), powerIntervalFromScaled (569611573038430903/1000000000000000000:ℚ) (4389558523127,4394832311158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6897411808689,6909228217145), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7288699058344,7299329494670)⟩,⟨powerIntervalFromScaled (64988116940867291/200000000000000000:ℚ) (1931022220660,1935658873814), powerIntervalFromScaled (382266213695330903/1000000000000000000:ℚ) (2449157990158,2454187903730)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6525743635087,6538592139657), powerIntervalFromScaled (44264759951/51394944000:ℚ) (7231840583514,7242649474107)⟩,⟨powerIntervalFromScaled (69393029389588469/200000000000000000:ℚ) (2125471212995,2130276682070), powerIntervalFromScaled (5566114038128713/12500000000000000:ℚ) (3061796951816,3067086312575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312)⟩,⟨powerIntervalFromScaled (92966135645488469/200000000000000000:ℚ) (3260352747439,3265685867508), powerIntervalFromScaled (7030098705382463/12500000000000000:ℚ) (4308583061726,4313876697073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7288699058344,7299329494670), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8106318918211,8114165342230)⟩,⟨powerIntervalFromScaled (51962712027128469/200000000000000000:ℚ) (1392104742473,1396113460644), powerIntervalFromScaled (4612419759057463/12500000000000000:ℚ) (2325758177993,2330710373109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (44264759951/51394944000:ℚ) (7231840583514,7242649474107), powerIntervalFromScaled (23155819133/25697472000:ℚ) (7977197626338,7985509926674)⟩,⟨powerIntervalFromScaled (59761800536106097/200000000000000000:ℚ) (1708127878022,1712535616723), powerIntervalFromScaled (98033168142802149/250000000000000000:ℚ) (2542187505632,2547269985290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6049967310430,6063994161312), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954)⟩,⟨powerIntervalFromScaled (83402330930506097/200000000000000000:ℚ) (2781575642390,2786770965227), powerIntervalFromScaled (127579999969902149/250000000000000000:ℚ) (3737528632646,3742896667555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8106318918211,8114165342230), powerIntervalFromScaled (814772927/856582400:ℚ) (8970989568683,8975479870486)⟩,⟨powerIntervalFromScaled (39962401659866097/200000000000000000:ℚ) (948058817145,951321658629), powerIntervalFromScaled (76171209775377149/250000000000000000:ℚ) (1757490160503,1761952072886)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (23155819133/25697472000:ℚ) (7977197626338,7985509926674), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (156181051560827943/1000000000000000000:ℚ) (661162374653,663786629804), powerIntervalFromScaled (164985118683212769/500000000000000000:ℚ) (1974905965099,1979583116568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6791362901452,6803483406954), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (224276854927512769/500000000000000000:ℚ) (3094692058318,3099989935168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8970989568683,8975479870486), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (30759739890827943/1000000000000000000:ℚ) (61372615273,61830174723), powerIntervalFromScaled (115295521565962769/500000000000000000:ℚ) (1169128047197,1172793190700)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13272638279437,13290046645993)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45092123506871531/200000000000000000:ℚ) (1131270293686,1134871232138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15138084632855,15167171260347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3890271260347/10000000000000:ℚ) (2512787467813,2517853880714)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13272638279437,13290046645993), powerIntervalFromScaled (31343332393/25697472000:ℚ) (15357138335437,15387669293721)⟩,⟨powerIntervalFromScaled (64024531562482913/1000000000000000000:ℚ) (179361408892,180416241276), powerIntervalFromScaled (355394323936330903/1000000000000000000:ℚ) (2201436096926,2206300324997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12216358322750,12227685805539), powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (259109768905230903/1000000000000000000:ℚ) (1386591402901,1390592292214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15138084632855,15167171260347), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17578558341263,17624525621310)⟩,⟨powerIntervalFromScaled (250569166904282913/1000000000000000000:ℚ) (1320241509535,1324145634366), powerIntervalFromScaled (579079956695230903/1000000000000000000:ℚ) (4496713949872,4501958132363)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (31343332393/25697472000:ℚ) (15357138335437,15387669293721), powerIntervalFromScaled (64733543101/51394944000:ℚ) (16460817461629,16498842956504)⟩,⟨powerIntervalFromScaled (218919129083709201/1000000000000000000:ℚ) (1083576316573,1087093725387), powerIntervalFromScaled (77593601517591719/200000000000000000:ℚ) (2502785629664,2507846462556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14400490567840,14424823743410), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520)⟩,⟨powerIntervalFromScaled (123254352324009201/1000000000000000000:ℚ) (467603104746,469696292427), powerIntervalFromScaled (59558209077911719/200000000000000000:ℚ) (1699621459115,1704019653554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17578558341263,17624525621310), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18872489529508,18928063318731)⟩,⟨powerIntervalFromScaled (441061129666309201/1000000000000000000:ℚ) (3019359948323,3024637560382), powerIntervalFromScaled (126178008762131719/200000000000000000:ℚ) (5097293418584,5102305127418)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (64733543101/51394944000:ℚ) (16460817461629,16498842956504), powerIntervalFromScaled (131513964517/102789888000:ℚ) (17028107778158,17070121217613)⟩,⟨powerIntervalFromScaled (74724405886375783/250000000000000000:ℚ) (1708869061674,1713277629055), powerIntervalFromScaled (48971782682446823/125000000000000000:ℚ) (2538788926106,2543869573952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15565157319554,15597073334520), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16165764882730,16201752049821)⟩,⟨powerIntervalFromScaled (52332902334500783/250000000000000000:ℚ) (1014860816105,1018252448669), powerIntervalFromScaled (38117168085046823/125000000000000000:ℚ) (1759621387266,1764085592613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18872489529508,18928063318731), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19537993513544,19598671227364)⟩,⟨powerIntervalFromScaled (135016207583350783/250000000000000000:ℚ) (4060488229348,4065828675208), powerIntervalFromScaled (80578657804334323/125000000000000000:ℚ) (5260507160776,5265437322138)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (131513964517/102789888000:ℚ) (17028107778158,17070121217613), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199)⟩,⟨powerIntervalFromScaled (322793072256988151/1000000000000000000:ℚ) (1912380472661,1916999483544), powerIntervalFromScaled (209831225912695103/500000000000000000:ℚ) (2807481045773,2812686729347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16165764882730,16201752049821), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (236558782714188151/1000000000000000000:ℚ) (1213657255931,1217395630988), powerIntervalFromScaled (168178809000995103/500000000000000000:ℚ) (2031083515244,2035810437208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19537993513544,19598671227364), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (573781645795588151/1000000000000000000:ℚ) (4436651202298,4441912443578), powerIntervalFromScaled (341330556450545103/500000000000000000:ℚ) (5720688442750,5725349649531)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056)⟩ ![
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199), powerIntervalFromScaled (269168563979/205579776000:ℚ) (17898429684431,17946731664696)⟩,⟨powerIntervalFromScaled (5675223149569749/15625000000000000:ℚ) (2272660884806,2277576727283), powerIntervalFromScaled (83279683137715673/200000000000000000:ℚ) (2775593484742,2780786365139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17089615470259,17132066645347)⟩,⟨powerIntervalFromScaled (4382829113844749/15625000000000000:ℚ) (1557215212552,1561444142400), powerIntervalFromScaled (66986382750735673/200000000000000000:ℚ) (2018501139855,2023217113818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20559512059176,20628228650943)⟩,⟨powerIntervalFromScaled (19507214135767623/31250000000000000:ℚ) (5018774131564,5023822372307), powerIntervalFromScaled (136909622862655673/200000000000000000:ℚ) (5743837129006,5748483343405)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (269168563979/205579776000:ℚ) (17898429684431,17946731664696), powerIntervalFromScaled (135607721147/102789888000:ℚ) (18193719466554,18244200406764)⟩,⟨powerIntervalFromScaled (374522130645747921/1000000000000000000:ℚ) (2376913395990,2381898940399), powerIntervalFromScaled (428841315671603589/1000000000000000000:ℚ) (2897767740590,2903006828679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17089615470259,17132066645347), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443)⟩,⟨powerIntervalFromScaled (293640709228547921/1000000000000000000:ℚ) (1665079236685,1669438032544), powerIntervalFromScaled (349261484539503589/1000000000000000000:ℚ) (2146082376039,2150904173770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20559512059176,20628228650943), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20906237253895,20977736856569)⟩,⟨powerIntervalFromScaled (640630368120247921/1000000000000000000:ℚ) (5212834863614,5217789617243), powerIntervalFromScaled (702194960652103589/1000000000000000000:ℚ) (5961743874300,5966242370267)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455)⟩ ![
    ⟨⟨powerIntervalFromScaled (135607721147/102789888000:ℚ) (18193719466554,18244200406764), powerIntervalFromScaled (91087440203/68526592000:ℚ) (18491605747800,18544307456027)⟩,⟨powerIntervalFromScaled (77093177752093021/200000000000000000:ℚ) (2479206953925,2484254401084), powerIntervalFromScaled (17636939840675971/40000000000000000:ℚ) (3017981651714,3023258867668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17403699643346,17448402095443), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17720857736507,17767860319077)⟩,⟨powerIntervalFromScaled (61292781287933021/200000000000000000:ℚ) (1772523441436,1777001447672), powerIntervalFromScaled (14531151292875971/40000000000000000:ℚ) (2273251340975,2278167597580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20906237253895,20977736856569), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21256078405652,21330413229157)⟩,⟨powerIntervalFromScaled (131343533498913021/200000000000000000:ℚ) (5405449347292,5410300894468), powerIntervalFromScaled (28781362933195971/40000000000000000:ℚ) (6178334830369,6182674994524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (91087440203/68526592000:ℚ) (18491605747800,18544307456027), powerIntervalFromScaled (68827299731/51394944000:ℚ) (18792091653650,18847056186908)⟩,⟨powerIntervalFromScaled (198021485969778563/500000000000000000:ℚ) (2579359635026,2584461719332), powerIntervalFromScaled (90528423224371757/200000000000000000:ℚ) (3136044791329,3141352650870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17720857736507,17767860319077), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011)⟩,⟨powerIntervalFromScaled (159484085405128563/500000000000000000:ℚ) (1879320060678,1883907129668), powerIntervalFromScaled (75396214646431757/200000000000000000:ℚ) (2399778667413,2404778596603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21256078405652,21330413229157), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21609039347236,21686261909435)⟩,⟨powerIntervalFromScaled (336245118862378563/500000000000000000:ℚ) (5596428723684,5601168060900), powerIntervalFromScaled (147312537674911757/200000000000000000:ℚ) (6393412585227,6397584571756)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564)⟩ ![
    ⟨⟨powerIntervalFromScaled (68827299731/51394944000:ℚ) (18792091653650,18847056186908), powerIntervalFromScaled (16315063367/12092928000:ℚ) (19095180289980,19152449952910)⟩,⟨powerIntervalFromScaled (101562715746194071/250000000000000000:ℚ) (2677198327043,2682348304243), powerIntervalFromScaled (463994409970059183/1000000000000000000:ℚ) (3251775107912,3257106710055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18041093864650,18090445758011), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18364412114007,18416162823415)⟩,⟨powerIntervalFromScaled (82787771021194071/250000000000000000:ℚ) (1985254000298,1989940492921), powerIntervalFromScaled (390365697020559183/1000000000000000000:ℚ) (2525446373673,2530519765698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21609039347236,21686261909435), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21965123886868,22045287011911)⟩,⟨powerIntervalFromScaled (171986408085844071/250000000000000000:ℚ) (5785590492174,5790209321347), powerIntervalFromScaled (753278115870159183/1000000000000000000:ℚ) (6606785927571,6610780648410)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564), powerIntervalFromScaled (75/128:ℚ) (3134998283829,3151801039970)⟩ ![
    ⟨⟨powerIntervalFromScaled (16315063367/12092928000:ℚ) (19095180289980,19152449952910), powerIntervalFromScaled (556759032793/411159552000:ℚ) (19247701597366,19306139766403)⟩,⟨powerIntervalFromScaled (42640257752162307/100000000000000000:ℚ) (2873691271552,2878921858401), powerIntervalFromScaled (9190849002888787/20000000000000000:ℚ) (3206231754948,3211554742679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18364412114007,18416162823415), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18527228303352,18580197086284)⟩,⟨powerIntervalFromScaled (35332575992432307/100000000000000000:ℚ) (2182715842505,2187565950827), powerIntervalFromScaled (7738963642650787/20000000000000000:ℚ) (2493166795145,2498222206693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21965123886868,22045287011911), powerIntervalFromScaled (99015454071/68526592000:ℚ) (22144338689391,22225992000177)⟩,⟨powerIntervalFromScaled (71339693721042307/100000000000000000:ℚ) (6101393527208,6105791224438), powerIntervalFromScaled (15030553470436787/20000000000000000:ℚ) (6584337689653,6588351538313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3134998283829,3151801039970), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (556759032793/411159552000:ℚ) (19247701597366,19306139766403), powerIntervalFromScaled (46567159259/34263296000:ℚ) (19400874743328,19460492086909)⟩,⟨powerIntervalFromScaled (107834809691545279/250000000000000000:ℚ) (2922494313137,2927741828279), powerIntervalFromScaled (464828587221787499/1000000000000000000:ℚ) (3260331290988,3265664407301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18527228303352,18580197086284), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332)⟩,⟨powerIntervalFromScaled (89822977341195279/250000000000000000:ℚ) (2236845902442,2241736204603), powerIntervalFromScaled (393280968164087499/1000000000000000000:ℚ) (2553085729256,2558174038315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (22144338689391,22225992000177), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22324335808553,22407492625236)⟩,⟨powerIntervalFromScaled (180250736992170279/250000000000000000:ℚ) (6196795321182,6201121473100), powerIntervalFromScaled (759528641054487499/1000000000000000000:ℚ) (6687141662258,6691067004836)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (77/128:ℚ) (3319244463219,3336156627661)⟩ ![
    ⟨⟨powerIntervalFromScaled (46567159259/34263296000:ℚ) (19400874743328,19460492086909), powerIntervalFromScaled (560852789423/411159552000:ℚ) (19554700110705,19615507327857)⟩,⟨powerIntervalFromScaled (436182427588096691/1000000000000000000:ℚ) (2970625271788,2975888317518), powerIntervalFromScaled (117505361773882789/250000000000000000:ℚ) (3313754287826,3319096121023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18690816542561,18745015896332), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18855177334538,18910619796555)⟩,⟨powerIntervalFromScaled (365176607511396691/1000000000000000000:ℚ) (2290646217262,2295574573916), powerIntervalFromScaled (99883173491332789/250000000000000000:ℚ) (2612677509667,2617796501264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22324335808553,22407492625236), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22505115713626,22589789394186)⟩,⟨powerIntervalFromScaled (728528534110596691/1000000000000000000:ℚ) (6291648058925,6295900955314), powerIntervalFromScaled (191862413432107789/250000000000000000:ℚ) (6789413397336,6793248406962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3319244463219,3336156627661), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (560852789423/411159552000:ℚ) (19554700110705,19615507327857), powerIntervalFromScaled (281449833869/205579776000:ℚ) (19709178081158,19771185901425)⟩,⟨powerIntervalFromScaled (220465925040599331/500000000000000000:ℚ) (3018065305655,3023342545676), powerIntervalFromScaled (475120711269756589/1000000000000000000:ℚ) (3366480996424,3371830201018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18855177334538,18910619796555), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122)⟩,⟨powerIntervalFromScaled (185489786232249331/500000000000000000:ℚ) (2344093845960,2349058181459), powerIntervalFromScaled (405703053939456589/1000000000000000000:ℚ) (2671918579416,2677066107038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22505115713626,22589789394186), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22686678872409,22772882812556)⟩,⟨powerIntervalFromScaled (367986705186649331/500000000000000000:ℚ) (6385930956916,6390108972705), powerIntervalFromScaled (775290402382856589/1000000000000000000:ℚ) (6891131261446,6894874200768)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (79/128:ℚ) (3509176028278,3526151622251)⟩ ![
    ⟨⟨powerIntervalFromScaled (281449833869/205579776000:ℚ) (19709178081158,19771185901425), powerIntervalFromScaled (188315515351/137053184000:ℚ) (19864309035184,19927528218542)⟩,⟨powerIntervalFromScaled (445587215826176981/1000000000000000000:ℚ) (3064796020197,3070086178649), powerIntervalFromScaled (480126065030983147/1000000000000000000:ℚ) (3418492106891,3423847402652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19020311180475,19077009328122), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19186218579863,19244185030388)⟩,⟨powerIntervalFromScaled (376700525757876981/1000000000000000000:ℚ) (2397166406782,2402164708713), powerIntervalFromScaled (411791746215583147/1000000000000000000:ℚ) (2730785919878,2735959904992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22686678872409,22772882812556), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22869025751237,22956773384310)⟩,⟨powerIntervalFromScaled (743337294951276981/1000000000000000000:ℚ) (6479623563894,6483725158413), powerIntervalFromScaled (783050581607783147/1000000000000000000:ℚ) (6992273950639,6995923171102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3509176028278,3526151622251), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (188315515351/137053184000:ℚ) (19864309035184,19927528218542), powerIntervalFromScaled (35437089023/25697472000:ℚ) (20020093352115,20084534688899)⟩,⟨powerIntervalFromScaled (45014823780684209/100000000000000000:ℚ) (3110799458621,3116101319097), powerIntervalFromScaled (242518598678509109/500000000000000000:ℚ) (3469768739337,3475128910319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19186218579863,19244185030388), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908)⟩,⟨powerIntervalFromScaled (38233919227474209/100000000000000000:ℚ) (2449842057433,2454872376118), powerIntervalFromScaled (208899236278959109/500000000000000000:ℚ) (2789257032547,2794455464082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22869025751237,22956773384310), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23052156814994,23141461611865)⟩,⟨powerIntervalFromScaled (75061990941214209/100000000000000000:ℚ) (6572705754172,6576729470399), powerIntervalFromScaled (395364944826809109/500000000000000000:ℚ) (7092820483970,7096374425094)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (81/128:ℚ) (3704817819178,3721809210705)⟩ ![
    ⟨⟨powerIntervalFromScaled (35437089023/25697472000:ℚ) (20020093352115,20084534688899), powerIntervalFromScaled (569040302683/411159552000:ℚ) (20176531410133,20242205720957)⟩,⟨powerIntervalFromScaled (90922926465901571/200000000000000000:ℚ) (3156058092899,3161370497444), powerIntervalFromScaled (9797076016571139/20000000000000000:ℚ) (3520292435267,3525656328823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19352900030505,19412147440908), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19520356028531,19580897095447)⟩,⟨powerIntervalFromScaled (77579060033701571/200000000000000000:ℚ) (2502099476675,2507159924628), powerIntervalFromScaled (8474458765551139/20000000000000000:ℚ) (2847309922022,2852530855817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23052156814994,23141461611865), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23236072527123,23326947996094)⟩,⟨powerIntervalFromScaled (151564195723481571/200000000000000000:ℚ) (6665157721290,6669102185082), powerIntervalFromScaled (15966560566845139/20000000000000000:ℚ) (7192750197305,7196207385942)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3704817819178,3721809210705), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (569040302683/411159552000:ℚ) (20176531410133,20242205720957), powerIntervalFromScaled (95181196833/68526592000:ℚ) (20333623586274,20400541721956)⟩,⟨powerIntervalFromScaled (91797223788907669/200000000000000000:ℚ) (3200554815326,3205876663410), powerIntervalFromScaled (247287785772358059/500000000000000000:ℚ) (3570045149487,3575411675255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19520356028531,19580897095447), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999)⟩,⟨powerIntervalFromScaled (78673716156867669/200000000000000000:ℚ) (2553917847152,2559006598514), powerIntervalFromScaled (214782426074508059/500000000000000000:ℚ) (2904923080129,2910164638359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23236072527123,23326947996094), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23420773349632,23513233036342)⟩,⟨powerIntervalFromScaled (152988046128707669/200000000000000000:ℚ) (6756959971916,6760823891238), powerIntervalFromScaled (402922351491658059/500000000000000000:ℚ) (7292042737413,7295401787000)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (83/128:ℚ) (3906194159400,3923152091936)⟩ ![
    ⟨⟨powerIntervalFromScaled (95181196833/68526592000:ℚ) (20333623586274,20400541721956), powerIntervalFromScaled (573134059313/411159552000:ℚ) (20491370256437,20559543097919)⟩,⟨powerIntervalFromScaled (14476950636620913/31250000000000000:ℚ) (3244272930589,3249603178071), powerIntervalFromScaled (249601104519879763/500000000000000000:ℚ) (3619009242460,3624377371340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19688587068406,19750434527999), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19857593642945,19920760270795)⟩,⟨powerIntervalFromScaled (12461211518283413/31250000000000000:ℚ) (2605276839379,2610392129313), powerIntervalFromScaled (217661963163679763/500000000000000000:ℚ) (2962075471053,2967335841614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23420773349632,23513233036342), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23606259743108,23700317230434)⟩,⟨powerIntervalFromScaled (24124293647114663/31250000000000000:ℚ) (6848093320061,6851875484202), powerIntervalFromScaled (406639811145629763/500000000000000000:ℚ) (7390678056314,7393937666117)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3906194159400,3923152091936), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (573134059313/411159552000:ℚ) (20491370256437,20559543097919), powerIntervalFromScaled (143795234407/102789888000:ℚ) (20649771795391,20719210253667)⟩,⟨powerIntervalFromScaled (233721631214134777/500000000000000000:ℚ) (3287196148298,3292533806372), powerIntervalFromScaled (2518667081026607/5000000000000000:ℚ) (3667167473134,3672536236249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19857593642945,19920760270795), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317)⟩,⟨powerIntervalFromScaled (202032800539534777/500000000000000000:ℚ) (2656156596780,2661296720844), powerIntervalFromScaled (2204999381351607/5000000000000000:ℚ) (3018746517428,3024023953307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23606259743108,23700317230434), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23792532166723,23888201074687)⟩,⟨powerIntervalFromScaled (389466105547684777/500000000000000000:ℚ) (6938538881542,6942238160324), powerIntervalFromScaled (4103162491536607/5000000000000000:ℚ) (7488636405890,7491795360236)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (85/128:ℚ) (4113328878855,4130202498758)⟩ ![
    ⟨⟨powerIntervalFromScaled (143795234407/102789888000:ℚ) (20649771795391,20719210253667), powerIntervalFromScaled (192409271981/137053184000:ℚ) (20808828576781,20879543592819)⟩,⟨powerIntervalFromScaled (235764186978329549/500000000000000000:ℚ) (3329308575968,3334652710092), powerIntervalFromScaled (254084449606523427/500000000000000000:ℚ) (3714502992161,3719871479798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20027376243324,20091874854317), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20197935359094,20263778807312)⟩,⟨powerIntervalFromScaled (204644409374979549/500000000000000000:ℚ) (2706537721686,2711701035176), powerIntervalFromScaled (223296210331173427/500000000000000000:ℚ) (3074916087302,3080208905920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23792532166723,23888201074687), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23979591078246,24076885063916)⟩,⟨powerIntervalFromScaled (392902205544929549/500000000000000000:ℚ) (7028278068682,7031893411660), powerIntervalFromScaled (413951523161373427/500000000000000000:ℚ) (7585898332723,7588955500225)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4113328878855,4130202498758), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (192409271981/137053184000:ℚ) (20808828576781,20879543592819), powerIntervalFromScaled (289637347129/205579776000:ℚ) (20968540973138,21040543517805)⟩,⟨powerIntervalFromScaled (475517486759385147/1000000000000000000:ℚ) (3370594712424,3375944441234), powerIntervalFromScaled (102501673488180101/200000000000000000:ℚ) (3760999335527,3766366696065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20197935359094,20263778807312), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803)⟩,⟨powerIntervalFromScaled (414428164990685147/1000000000000000000:ℚ) (2756401262248,2761586179520), powerIntervalFromScaled (90420256268140101/200000000000000000:ℚ) (3130564481898,3135871064423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23979591078246,24076885063916), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24167436934051,24266369691447)⟩,⟨powerIntervalFromScaled (792593736905885147/1000000000000000000:ℚ) (7117292585269,7120823020925), powerIntervalFromScaled (167018196961020101/200000000000000000:ℚ) (7682444673162,7685399005933)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358)⟩ ![
    ⟨⟨powerIntervalFromScaled (289637347129/205579776000:ℚ) (20968540973138,21040543517805), powerIntervalFromScaled (581321572573/411159552000:ℚ) (21128909355885,21202210429874)⟩,⟨powerIntervalFromScaled (239705167765893349/500000000000000000:ℚ) (3411039441584,3416393935796), powerIntervalFromScaled (516751533402470927/1000000000000000000:ℚ) (3806640418540,3812005857366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20369271478190,20436472656803), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20541385086941,20609956928101)⟩,⟨powerIntervalFromScaled (209741693018493349/500000000000000000:ℚ) (2805728700147,2810933693912), powerIntervalFromScaled (457526183225170927/1000000000000000000:ℚ) (3185672424135,3190991214785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24167436934051,24266369691447), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24356070189128,24456655449128)⟩,⟨powerIntervalFromScaled (399649965811543349/500000000000000000:ℚ) (7205564421711,7209009056636), powerIntervalFromScaled (842196035327870927/1000000000000000000:ℚ) (7778256548615,7781107081478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (581321572573/411159552000:ℚ) (21128909355885,21202210429874), powerIntervalFromScaled (24307018787/17131648000:ℚ) (21289934095343,21364544729098)⟩,⟨powerIntervalFromScaled (483206657799982113/1000000000000000000:ℚ) (3450628026632,3455986507932), powerIntervalFromScaled (104179622535400559/200000000000000000:ℚ) (3851410530166,3856773308575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20541385086941,20609956928101), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819)⟩,⟨powerIntervalFromScaled (424454230905582113/1000000000000000000:ℚ) (2854501939086,2859725539690), powerIntervalFromScaled (92573370849820559/200000000000000000:ℚ) (3240221047827,3245550553145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24356070189128,24456655449128), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24545491297089,24647742827336)⟩,⟨powerIntervalFromScaled (805922741124282113/1000000000000000000:ℚ) (7293075850425,7296433868500), powerIntervalFromScaled (169843584500160559/200000000000000000:ℚ) (7873315361022,7876061210709)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406)⟩ ![
    ⟨⟨powerIntervalFromScaled (24307018787/17131648000:ℚ) (21289934095343,21364544729098), powerIntervalFromScaled (585415329203/411159552000:ℚ) (21451615560742,21527546814381)⟩,⟨powerIntervalFromScaled (243453096929328393/500000000000000000:ℚ) (3489346104523,3494707844437), powerIntervalFromScaled (524947823843537637/1000000000000000000:ℚ) (3895294327703,3900653761786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20714276670090,20784232144819), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20887946710793,20959298828883)⟩,⟨powerIntervalFromScaled (214670225666678393/500000000000000000:ℚ) (2902703293987,2907944088664), powerIntervalFromScaled (468123025293737637/1000000000000000000:ℚ) (3294191887546,3299530675657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24545491297089,24647742827336), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24735700710180,24839632314988)⟩,⟨powerIntervalFromScaled (406230957016628393/500000000000000000:ℚ) (7379809421406,7383080082973), powerIntervalFromScaled (856156373904237637/1000000000000000000:ℚ) (7967602788543,7970243152887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (585415329203/411159552000:ℚ) (21451615560742,21527546814381), powerIntervalFromScaled (293731103759/205579776000:ℚ) (21613954120223,21691217083468)⟩,⟨powerIntervalFromScaled (12262717167818347/25000000000000000:ℚ) (3527179680837,3532543999597), powerIntervalFromScaled (132225097104045569/250000000000000000:ℚ) (3938276831763,3943632291278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20887946710793,20959298828883), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543)⟩,⟨powerIntervalFromScaled (10853545042945847/25000000000000000:ℚ) (2950315480831,2955572112942), powerIntervalFromScaled (118323607530920569/250000000000000000:ℚ) (3347566869057,3352913568913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24735700710180,24839632314988), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24926698879288,25032324399550)⟩,⟨powerIntervalFromScaled (20472930041413347/25000000000000000:ℚ) (7465747958004,7468930599026), powerIntervalFromScaled (215752780006095569/250000000000000000:ℚ) (8061100781415,8063634938538)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932)⟩ ![
    ⟨⟨powerIntervalFromScaled (293731103759/205579776000:ℚ) (21613954120223,21691217083468), powerIntervalFromScaled (11559001683/8061952000:ℚ) (21776950140847,21855555932953)⟩,⟨powerIntervalFromScaled (123503470504874573/250000000000000000:ℚ) (3564115124929,3569481390320), powerIntervalFromScaled (133188882695383163/250000000000000000:ℚ) (3980343421537,3985694328776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21062395690641,21135157500543), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21237624089666,21311808678387)⟩,⟨powerIntervalFromScaled (109714509765324573/250000000000000000:ℚ) (2997321607122,3002592775376), powerIntervalFromScaled (119595201331233163/250000000000000000:ℚ) (3400328300326,3405681600928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24926698879288,25032324399550), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25118486253953,25225819567046)⟩,⟨powerIntervalFromScaled (206322089481499573/250000000000000000:ℚ) (7550874552870,7553968584094), powerIntervalFromScaled (217445473547708163/250000000000000000:ℚ) (8153791557989,8156218865473)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559001683/8061952000:ℚ) (21776950140847,21855555932953), powerIntervalFromScaled (147888991037/102789888000:ℚ) (21940603988604,22020563758281)⟩,⟨powerIntervalFromScaled (248710764016612461/500000000000000000:ℚ) (3600139165386,3605506791589), powerIntervalFromScaled (536512978138316869/1000000000000000000:ℚ) (4021479830362,4026825658996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21237624089666,21311808678387), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350)⟩,⟨powerIntervalFromScaled (221744461457562461/500000000000000000:ℚ) (3043705162908,3048989620566), powerIntervalFromScaled (483381890245216869/1000000000000000000:ℚ) (3452458863047,3457817512651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25118486253953,25225819567046), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25311063282373,25420118302070)⟩,⟨powerIntervalFromScaled (415787569671912461/500000000000000000:ℚ) (7635172564083,7638177470188), powerIntervalFromScaled (876468432517216869/1000000000000000000:ℚ) (8245657600937,8247977495002)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (147888991037/102789888000:ℚ) (21940603988604,22020563758281), powerIntervalFromScaled (99274953463/68526592000:ℚ) (22269886624150,22352587912573)⟩,⟨powerIntervalFromScaled (487511973881763117/1000000000000000000:ℚ) (3495699005085,3501061219650), powerIntervalFromScaled (4454457250561021/8000000000000000:ℚ) (4245956622244,4251264087979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21413632386352,21489252879350), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192)⟩,⟨powerIntervalFromScaled (434814813656563117/1000000000000000000:ℚ) (2957008910849,2962267679139), powerIntervalFromScaled (4049604848656221/8000000000000000:ℚ) (3693473639418,3698842358704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25311063282373,25420118302070), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25698588086620,25811128405969)⟩,⟨powerIntervalFromScaled (824557903258663117/1000000000000000000:ℚ) (7541099274492,7544203552332), powerIntervalFromScaled (7221289645277821/8000000000000000:ℚ) (8608637038017,8610518095952)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (99274953463/68526592000:ℚ) (22269886624150,22352587912573), powerIntervalFromScaled (18741983669/12848736000:ℚ) (22601804933578,22687292687289)⟩,⟨powerIntervalFromScaled (98701744145932221/200000000000000000:ℚ) (3558784561258,3564150580315), powerIntervalFromScaled (563965229164221829/1000000000000000000:ℚ) (4326048357787,4331337898599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21767990578974,21846522410192), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960)⟩,⟨powerIntervalFromScaled (88663823242412221/200000000000000000:ℚ) (3042000378483,3047284366050), powerIntervalFromScaled (515932980031321829/1000000000000000000:ℚ) (3797822195199,3803188067809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25698588086620,25811128405969), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26089276851141,26205358559704)⟩,⟨powerIntervalFromScaled (167275773395332221/200000000000000000:ℚ) (7699783913961,7702719590257), powerIntervalFromScaled (915771816405721829/1000000000000000000:ℚ) (8792172426946,8793823047272)⟩⟩])

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (18741983669/12848736000:ℚ) (22601804933578,22687292687289), powerIntervalFromScaled (301918617019/205579776000:ℚ) (22936361806872,23024681205509)⟩,⟨powerIntervalFromScaled (499110241606796977/1000000000000000000:ℚ) (3618033888913,3623401995334), powerIntervalFromScaled (114145684707719511/200000000000000000:ℚ) (4402155531368,4407426035058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22125474065853,22206970195960), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850)⟩,⟨powerIntervalFromScaled (451477154834296977/1000000000000000000:ℚ) (3124243944075,3129549036417), powerIntervalFromScaled (105064066874539511/200000000000000000:ℚ) (3899338851047,3904697940495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26089276851141,26205358559704), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26483133114149,26602812589405)⟩,⟨powerIntervalFromScaled (847857433363096977/1000000000000000000:ℚ) (7854869209398,7857635504210), powerIntervalFromScaled (185708312385639511/200000000000000000:ℚ) (8972109478843,8973528761222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (301918617019/205579776000:ℚ) (22936361806872,23024681205509), powerIntervalFromScaled (50660915889/34263296000:ℚ) (23273560117493,23364756572666)⟩,⟨powerIntervalFromScaled (126078662094226307/250000000000000000:ℚ) (3673359444178,3678728221667), powerIntervalFromScaled (288547335876367951/500000000000000000:ℚ) (4474178413230,4479429134116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22486086620263,22570600313850), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710)⟩,⟨powerIntervalFromScaled (114821782429001307/250000000000000000:ℚ) (3203626007581,3208948474029), powerIntervalFromScaled (267180348028567951/500000000000000000:ℚ) (3997900339969,4003249155129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26483133114149,26602812589405), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26880160393228,27003494299159)⟩,⟨powerIntervalFromScaled (214747944776151307/250000000000000000:ℚ) (8006235541469,8008832214383), powerIntervalFromScaled (470484222201017951/500000000000000000:ℚ) (9148318806157,9149506448580)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (50660915889/34263296000:ℚ) (23273560117493,23364756572666), powerIntervalFromScaled (306012373649/205579776000:ℚ) (23613402722583,23707521876768)⟩,⟨powerIntervalFromScaled (10182401765273443/20000000000000000:ℚ) (3724679080643,3730047393789), powerIntervalFromScaled (29153097257651549/50000000000000000:ℚ) (4542022477831,4547253017170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22849831991738,22937416815710), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389)⟩,⟨powerIntervalFromScaled (9334945513763443/20000000000000000:ℚ) (3280038320216,3285374799594), powerIntervalFromScaled (27152606515756549/50000000000000000:ℚ) (4093388517212,4098723998159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26880160393228,27003494299159), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27280362185597,27407407471289)⟩,⟨powerIntervalFromScaled (17395602316743443/20000000000000000:ℚ) (8153767168623,8156194504425), powerIntervalFromScaled (47652525230256549/50000000000000000:ℚ) (9320674852122,9321631136982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (306012373649/205579776000:ℚ) (23613402722583,23707521876768), powerIntervalFromScaled (77014812991/51394944000:ℚ) (23955892463169,24052980188613)⟩,⟨powerIntervalFromScaled (513524742520501519/1000000000000000000:ℚ) (3771915972962,3777282946980), powerIntervalFromScaled (294314126317043731/500000000000000000:ℚ) (4605598324966,4610808611064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23216713906402,23307423728389), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071)⟩,⟨powerIntervalFromScaled (473855860902401519/1000000000000000000:ℚ) (3353377812211,3358725298139), powerIntervalFromScaled (275696369589943731/500000000000000000:ℚ) (4185690200696,4191009704203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27280362185597,27407407471289), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27683741968363,27814555866625)⟩,⟨powerIntervalFromScaled (880220688821901519/1000000000000000000:ℚ) (8297352142471,8299610936662), powerIntervalFromScaled (482392910217643731/500000000000000000:ℚ) (9489055807631,9489781587618)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (77014812991/51394944000:ℚ) (23955892463169,24052980188613), powerIntervalFromScaled (9180970841/6046464000:ℚ) (24648824635538,24751988033914)⟩,⟨powerIntervalFromScaled (243305305858996059/500000000000000000:ℚ) (3486247620711,3491609123006), powerIntervalFromScaled (2456550728222337/3906250000000000:ℚ) (5073516565847,5078539524469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23586736067282,23680625054071), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846)⟩,⟨powerIntervalFromScaled (224847486064646059/500000000000000000:ℚ) (3106218025314,3111518765134), powerIntervalFromScaled (4666725517329049/7812500000000000:ℚ) (4705669340294,4710845161801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27683741968363,27814555866625), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28500049314463,28638573264377)⟩,⟨powerIntervalFromScaled (429697781118696059/500000000000000000:ℚ) (8011741945947,8014332369292), powerIntervalFromScaled (31797984670975571/31250000000000000:ℚ) (10257195668876,10257576087127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (9180970841/6046464000:ℚ) (24648824635538,24751988033914), powerIntervalFromScaled (13176948551/8565824000:ℚ) (25352379047914,25461804338599)⟩,⟨powerIntervalFromScaled (49205544738593411/100000000000000000:ℚ) (3543463416833,3548828662980), powerIntervalFromScaled (319264037071463263/500000000000000000:ℚ) (5187827782650,5192795182719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24336215826182,24436626831846), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640)⟩,⟨powerIntervalFromScaled (46079456645033411/100000000000000000:ℚ) (3219020295238,3224345796598), powerIntervalFromScaled (306446504423513263/500000000000000000:ℚ) (4885979529973,4891085464612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28500049314463,28638573264377), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29329109855609,29475576159255)⟩,⟨powerIntervalFromScaled (87717791527843411/100000000000000000:ℚ) (8255424249384,8257732635930), powerIntervalFromScaled (519952628104263263/500000000000000000:ℚ) (10588269953048,10589153918232)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (13176948551/8565824000:ℚ) (25352379047914,25461804338599), powerIntervalFromScaled (160170260927/102789888000:ℚ) (26066577868033,26182453070353)⟩,⟨powerIntervalFromScaled (99172311347131129/200000000000000000:ℚ) (3583633650301,3589000718579), powerIntervalFromScaled (32327303048193587/50000000000000000:ℚ) (5283406664245,5288324788411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25098300442411,25205453685640), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916)⟩,⟨powerIntervalFromScaled (94090739237071129/200000000000000000:ℚ) (3318213544525,3323556048241), powerIntervalFromScaled (31350721586008587/50000000000000000:ℚ) (5051548706239,5056581914400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29329109855609,29475576159255), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30170950709723,30325593890820)⟩,⟨powerIntervalFromScaled (178706927501031129/200000000000000000:ℚ) (8481599822506,8483637051284), powerIntervalFromScaled (53043007150528587/50000000000000000:ℚ) (10901397044016,10902771202382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (160170260927/102789888000:ℚ) (26066577868033,26182453070353), powerIntervalFromScaled (81108569621/51394944000:ℚ) (26791443023869,26913957940707)⟩,⟨powerIntervalFromScaled (249007973236092527/500000000000000000:ℚ) (3606434812957,3611802622866), powerIntervalFromScaled (652916469132657179/1000000000000000000:ℚ) (5359737993925,5364614953000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25873018739684,25987136777916), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641)⟩,⟨powerIntervalFromScaled (239330016818642527/500000000000000000:ℚ) (3403232313330,3408585942400), powerIntervalFromScaled (639691365726057179/1000000000000000000:ℚ) (5201660596224,5206621022500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30170950709723,30325593890820), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31025598695955,31188655479214)⟩,⟨powerIntervalFromScaled (454226615320592527/500000000000000000:ℚ) (8689568470902,8691348610843), powerIntervalFromScaled (1080386222983357179/1000000000000000000:ℚ) (11195751446586,11197598415202)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81108569621/51394944000:ℚ) (26791443023869,26913957940707), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (211882151193337231/500000000000000000:ℚ) (2847716570908,2852937656195), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26660399200538,26781706906641), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (205329960026787231/500000000000000000:ℚ) (2719812385230,2724981579976), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31025598695955,31188655479214), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (423589934797637231/500000000000000000:ℚ) (7845687590265,7848464038179), powerIntervalFromScaled (296848380684522973/250000000000000000:ℚ) (12851981804314,12856692225160)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T15Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T15Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T15Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T15Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T15Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T15Pack4Fast.wy smallRowParametersB6T15Pack4Fast.wz smallRowParametersB6T15Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T16Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(409375663/642436800:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(8179679273129/8000000000000:ℚ),(2478183273129/8000000000000:ℚ),(3129/50000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (31885837/160609200:ℚ) (299423211449,304303669937)⟩,⟨powerIntervalFromScaled (14971160572337231/500000000000000000:ℚ) (59001366166,59444662662), powerIntervalFromScaled (141758771710079511/200000000000000000:ℚ) (6043885346813,6048325123567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (1263498283/12848736000:ℚ) (65191342247,66721035904)⟩,⟨powerIntervalFromScaled (3259567112237231/500000000000000000:ℚ) (6342212848,6410681098), powerIntervalFromScaled (124620790270979511/200000000000000000:ℚ) (5005524923169,5010579152435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (44982853/535364000:ℚ) (46338641413,47500624390)⟩,⟨powerIntervalFromScaled (2316932070537231/500000000000000000:ℚ) (3849120342,3893508520), powerIntervalFromScaled (124620790270979511/200000000000000000:ℚ) (5005524923169,5010579152435)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (299423211449,304303669937), powerIntervalFromScaled (12240313/200761500:ℚ) (23104322531,23759763734)⟩,⟨powerIntervalFromScaled (103904816388252221/200000000000000000:ℚ) (3836556940573,3841920686203), powerIntervalFromScaled (181507123242535673/200000000000000000:ℚ) (8676730758976,8678526980515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1263498283/12848736000:ℚ) (65191342247,66721035904), powerIntervalFromScaled (943419449/6424368000:ℚ) (155638659098,158653163542)⟩,⟨powerIntervalFromScaled (101206948392092221/200000000000000000:ℚ) (3691703264763,3697071995595), powerIntervalFromScaled (176755470561875673/200000000000000000:ℚ) (8346446304007,8348646637451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (46338641413,47500624390), powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136)⟩,⟨powerIntervalFromScaled (99718293720212221/200000000000000000:ℚ) (3612533640223,3617901612810), powerIntervalFromScaled (176371062331595673/200000000000000000:ℚ) (8319904161721,8322136153623)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB6T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (23104322531,23759763734), powerIntervalFromScaled (306312941/1606092000:ℚ) (274446053428,279031375958)⟩,⟨powerIntervalFromScaled (847459156845388151/1000000000000000000:ℚ) (7849471780522,7852244045745), powerIntervalFromScaled (198230655936891719/200000000000000000:ℚ) (9870841221200,9871028356304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (943419449/6424368000:ℚ) (155638659098,158653163542), powerIntervalFromScaled (6924014977/25697472000:ℚ) (580917802269,588586110944)⟩,⟨powerIntervalFromScaled (816503683346788151/1000000000000000000:ℚ) (7433580205697,7436795963446), powerIntervalFromScaled (195579969205551719/200000000000000000:ℚ) (9678343550271,9678805013370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136), powerIntervalFromScaled (5106487/16730125:ℚ) (761433547528,770523301416)⟩,⟨powerIntervalFromScaled (798309964299588151/1000000000000000000:ℚ) (7192512097188,7195969518770), powerIntervalFromScaled (194111448033231719/200000000000000000:ℚ) (9572214644670,9572824974461)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (274446053428,279031375958), powerIntervalFromScaled (821016319/3212184000:ℚ) (518067661262,525183375176)⟩,⟨powerIntervalFromScaled (939622366101182913/1000000000000000000:ℚ) (9129179507773,9130392551206), powerIntervalFromScaled (126234684590252113/125000000000000000:ℚ) (10144620911355,10144833645313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6924014977/25697472000:ℚ) (580917802269,588586110944), powerIntervalFromScaled (3399673427/10278988800:ℚ) (906330036227,916413556097)⟩,⟨powerIntervalFromScaled (900499348009082913/1000000000000000000:ℚ) (8578491078993,8580409444916), powerIntervalFromScaled (122403787729739613/125000000000000000:ℚ) (9697613348286,9698047599357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (761433547528,770523301416), powerIntervalFromScaled (396278647/1070728000:ℚ) (1156798403074,1168354041826)⟩,⟨powerIntervalFromScaled (875305299436182913/1000000000000000000:ℚ) (8229653978624,8231992692463), powerIntervalFromScaled (120147340914002113/125000000000000000:ℚ) (9437198913831,9437996150551)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (518067661262,525183375176), powerIntervalFromScaled (74016923/256974720:ℚ) (671407451547,679816577348)⟩,⟨powerIntervalFromScaled (484141586181421109/500000000000000000:ℚ) (9539420802433,9540076786374), powerIntervalFromScaled (100398461932976269/100000000000000000:ℚ) (10058261898237,10058347234640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3399673427/10278988800:ℚ) (906330036227,916413556097), powerIntervalFromScaled (37147071451/102789888000:ℚ) (1098509933808,1109747682385)⟩,⟨powerIntervalFromScaled (462645030929571109/500000000000000000:ℚ) (8926183553130,8927662384428), powerIntervalFromScaled (96515838183326269/100000000000000000:ℚ) (9494417008651,9495135377539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1156798403074,1168354041826), powerIntervalFromScaled (862020773/2141456000:ℚ) (1388144287346,1400833517243)⟩,⟨powerIntervalFromScaled (448090739186671109/500000000000000000:ℚ) (8518380953858,8520373249659), powerIntervalFromScaled (94011154514856269/100000000000000000:ℚ) (9136133463303,9137337284440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (671407451547,679816577348), powerIntervalFromScaled (257351689/803046000:ℚ) (846363491089,856049849560)⟩,⟨powerIntervalFromScaled (193853709843067291/200000000000000000:ℚ) (9553626337125,9554262564866), powerIntervalFromScaled (1004866649409530903/1000000000000000000:ℚ) (10071173100784,10071277415182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37147071451/102789888000:ℚ) (1098509933808,1109747682385), powerIntervalFromScaled (1679058693/4282912000:ℚ) (1310747374050,1323078855952)⟩,⟨powerIntervalFromScaled (184513129715227291/200000000000000000:ℚ) (8887759959887,8889288348021), powerIntervalFromScaled (962156401183430903/1000000000000000000:ℚ) (9451245426799,9452023348868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1388144287346,1400833517243), powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245)⟩,⟨powerIntervalFromScaled (177852647069367291/200000000000000000:ℚ) (8422349744321,8424458865848), powerIntervalFromScaled (933192965829630903/1000000000000000000:ℚ) (9037937902578,9039271233214)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (846363491089,856049849560), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1262677673338,1274776387652)⟩,⟨powerIntervalFromScaled (188750491118688469/200000000000000000:ℚ) (9187943664116,9189078532600), powerIntervalFromScaled (12665339218126213/12500000000000000:ℚ) (10193813432059,10194099216528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679058693/4282912000:ℚ) (1310747374050,1323078855952), powerIntervalFromScaled (23299041497/51394944000:ℚ) (1796496259108,1810765204844)⟩,⟨powerIntervalFromScaled (178030714774848469/200000000000000000:ℚ) (8434689087858,8436783287007), powerIntervalFromScaled (12084859364424963/12500000000000000:ℚ) (9517889449005,9518575318705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245), powerIntervalFromScaled (107041121/214145600:ℚ) (2220680301457,2236132971341)⟩,⟨powerIntervalFromScaled (169523359444908469/200000000000000000:ℚ) (7851607976816,7854377879714), powerIntervalFromScaled (11670326350464963/12500000000000000:ℚ) (9044075641186,9045400922148)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1262677673338,1274776387652), powerIntervalFromScaled (144618763/321218400:ℚ) (1769826015113,1784006089008)⟩,⟨powerIntervalFromScaled (183791877289426097/200000000000000000:ℚ) (8836980013857,8838573524114), powerIntervalFromScaled (247262240897202149/250000000000000000:ℚ) (9840197318054,9840428492359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23299041497/51394944000:ℚ) (1796496259108,1810765204844), powerIntervalFromScaled (13224689339/25697472000:ℚ) (2365616374906,2381383646829)⟩,⟨powerIntervalFromScaled (171844326133006097/200000000000000000:ℚ) (8009369888227,8011963004448), powerIntervalFromScaled (233916776252952149/250000000000000000:ℚ) (9073014841090,9074302086490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2220680301457,2236132971341), powerIntervalFromScaled (151167271/267682000:ℚ) (2893941658621,2910525345189)⟩,⟨powerIntervalFromScaled (161261492165806097/200000000000000000:ℚ) (7298169664221,7301522593260), powerIntervalFromScaled (223312175194227149/250000000000000000:ℚ) (8477629393026,8479671458330)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1769826015113,1784006089008), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (475353699244462769/500000000000000000:ℚ) (9287169869798,9288171495337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13224689339/25697472000:ℚ) (2365616374906,2381383646829), powerIntervalFromScaled (409375663/642436800:ℚ) (3761081936458,3778068942298)⟩,⟨powerIntervalFromScaled (737249848007227943/1000000000000000000:ℚ) (6402140444782,6406305381623), powerIntervalFromScaled (445564181254812769/500000000000000000:ℚ) (8448205392808,8450283216067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2893941658621,2910525345189), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (419147917069062769/500000000000000000:ℚ) (7725615659356,7728523436057)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T16Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (674132563/803046000:ℚ) (6840543277059,6852523696024)⟩,⟨powerIntervalFromScaled (553047037997/1250000000000:ℚ) (3033155508505,3038437034729), powerIntervalFromScaled (175507593152131531/200000000000000000:ℚ) (8260382057290,8262684595875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/642436800:ℚ) (3761081936458,3778068942298), powerIntervalFromScaled (11337850441/12848736000:ℚ) (7622625617199,7632167391039)⟩,⟨powerIntervalFromScaled (3644732608961/10000000000000:ℚ) (2284194667296,2289118558756), powerIntervalFromScaled (161608342399111531/200000000000000000:ℚ) (7321145678624,7324475588880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274)⟩,⟨powerIntervalFromScaled (1122262710363/5000000000000:ℚ) (1123878123120,1127466310720), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6840543277059,6852523696024), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (695963377852911849/1000000000000000000:ℚ) (5884501999296,5889054207682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11337850441/12848736000:ℚ) (7622625617199,7632167391039), powerIntervalFromScaled (2414697937/2141456000:ℚ) (12961399479431,12976973944320)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (617755143838911849/1000000000000000000:ℚ) (4942789293763,4947871182570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (477205713553111849/1000000000000000000:ℚ) (3388115785664,3393467665299)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113164703386035673/200000000000000000:ℚ) (4346918061002,4352202574373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/2141456000:ℚ) (12961399479431,12976973944320), powerIntervalFromScaled (17638524803/12848736000:ℚ) (19825310834537,19888224961025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (122109549064295673/200000000000000000:ℚ) (4858651593792,4863768753198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187808280209695673/200000000000000000:ℚ) (9120922939591,9122146922817)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19381514685689,19440982677112), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23602643789838,23696670063719)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (127585461871919511/200000000000000000:ℚ) (5180688595940,5185659574194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17638524803/12848736000:ℚ) (19825310834537,19888224961025), powerIntervalFromScaled (12809128929/8565824000:ℚ) (23848494732141,23944649098376)⟩,⟨powerIntervalFromScaled (970406728583411/100000000000000000:ℚ) (11349793642,11462589481), powerIntervalFromScaled (132545042565059511/200000000000000000:ℚ) (5477943113403,5482753206387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295), powerIntervalFromScaled (429021187/267682000:ℚ) (27701078293551,27832054776477)⟩,⟨powerIntervalFromScaled (33553186092723411/100000000000000000:ℚ) (2023792883448,2028513475697), powerIntervalFromScaled (210293156127079511/200000000000000000:ℚ) (10760661954036,10761814144227)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23602643789838,23696670063719), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25881376978941,25995570755364)⟩,⟨powerIntervalFromScaled (125811269326342527/500000000000000000:ℚ) (1328369119492,1332285354538), powerIntervalFromScaled (31392891473248587/50000000000000000:ℚ) (5061492404692,5066520990637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12809128929/8565824000:ℚ) (23848494732141,23944649098376), powerIntervalFromScaled (16001022151/10278988800:ℚ) (26010352655853,26125716741571)⟩,⟨powerIntervalFromScaled (138103816441492527/500000000000000000:ℚ) (1522469106783,1526653914927), powerIntervalFromScaled (32043621404283587/50000000000000000:ℚ) (5215716642962,5220669927982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27701078293551,27832054776477), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30180027976097,30334759929480)⟩,⟨powerIntervalFromScaled (330732994511992527/500000000000000000:ℚ) (5462722605080,5467541518216), powerIntervalFromScaled (53088837343828587/50000000000000000:ℚ) (10915159364784,10916555372368)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25881376978941,25995570755364), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (166378848946937231/500000000000000000:ℚ) (1999360581294,2004059681167), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16001022151/10278988800:ℚ) (26010352655853,26125716741571), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (172827632792537231/500000000000000000:ℚ) (2113742382317,2118538429483), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30180027976097,30334759929480), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (381311398804737231/500000000000000000:ℚ) (6727033223613,6730923600600), powerIntervalFromScaled (296848380684522973/250000000000000000:ℚ) (12851981804314,12856692225160)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB6T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T16Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T16Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (322836769/535364000:ℚ) (3336755667659,3353675734379)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67985366528399511/200000000000000000:ℚ) (2062691438472,2067445362362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (380041987/755808000:ℚ) (2249477261081,2264995828443)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85046753483119511/200000000000000000:ℚ) (2862174737692,2867401154235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (984065355721,994636483672), powerIntervalFromScaled (221487453/428291200:ℚ) (2390747178677,2406564755804)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85046753483119511/200000000000000000:ℚ) (2862174737692,2867401154235)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3336755667659,3353675734379), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4268877354749,4285655930991)⟩,⟨powerIntervalFromScaled (18666893043112221/200000000000000000:ℚ) (311321888399,312901064319), powerIntervalFromScaled (7746753239339139/20000000000000000:ℚ) (2496838924662,2501896412266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380041987/755808000:ℚ) (2249477261081,2264995828443), powerIntervalFromScaled (4989435291/8565824000:ℚ) (3095013000485,3111785516733)⟩,⟨powerIntervalFromScaled (42144301328272221/200000000000000000:ℚ) (1024733924595,1028144036551), powerIntervalFromScaled (9921310052495139/20000000000000000:ℚ) (3585790166858,3591157314316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2390747178677,2406564755804), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3347919433424,3364844316721)⟩,⟨powerIntervalFromScaled (37083125328512221/200000000000000000:ℚ) (849816562934,852877346185), powerIntervalFromScaled (9638770217303139/20000000000000000:ℚ) (3437387535297,3442744757211)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4268877354749,4285655930991), powerIntervalFromScaled (1524218139/2141456000:ℚ) (4781601678612,4797887003892)⟩,⟨powerIntervalFromScaled (23930863389924209/100000000000000000:ℚ) (1234352194041,1238123785707), powerIntervalFromScaled (377241679204159183/1000000000000000000:ℚ) (2402206053285,2407207490848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4989435291/8565824000:ℚ) (3095013000485,3111785516733), powerIntervalFromScaled (31983490061/51394944000:ℚ) (3572661237882,3589647335899)⟩,⟨powerIntervalFromScaled (36013260069854209/100000000000000000:ℚ) (2244507045937,2249402881308), powerIntervalFromScaled (494628114630559183/1000000000000000000:ℚ) (3570600031483,3575966580879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3347919433424,3364844316721), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3892078944304,3909040810387)⟩,⟨powerIntervalFromScaled (32819325324974209/100000000000000000:ℚ) (1959366134524,1964029109414), powerIntervalFromScaled (469337471336659183/1000000000000000000:ℚ) (3306701995386,3312042750291)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524218139/2141456000:ℚ) (4781601678612,4797887003892), powerIntervalFromScaled (120138137/160609200:ℚ) (5325810736663,5341295730237)⟩,⟨powerIntervalFromScaled (134066412067928563/500000000000000000:ℚ) (1457797484712,1461897066578), powerIntervalFromScaled (79789016271555673/200000000000000000:ℚ) (2607057850199,2612174033757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31983490061/51394944000:ℚ) (3572661237882,3589647335899), powerIntervalFromScaled (4253796047/6424368000:ℚ) (4087458622449,4104345449203)⟩,⟨powerIntervalFromScaled (195913926119628563/500000000000000000:ℚ) (2539297001137,2544377923254), powerIntervalFromScaled (103967825086155673/200000000000000000:ℚ) (3839961028406,3845324559767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3892078944304,3909040810387), powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277)⟩,⟨powerIntervalFromScaled (176267833365928563/500000000000000000:ℚ) (2175578959159,2180423622902), powerIntervalFromScaled (97579470957715673/200000000000000000:ℚ) (3499742451775,3505104959672)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5325810736663,5341295730237), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5901771613725,5916130971353)⟩,⟨powerIntervalFromScaled (283749197305888151/1000000000000000000:ℚ) (1583666180547,1587927938358), powerIntervalFromScaled (50945133253996823/125000000000000000:ℚ) (2689839346536,2694995126959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/6424368000:ℚ) (4087458622449,4104345449203), powerIntervalFromScaled (12025748897/17131648000:ℚ) (4639799201873,4656247489846)⟩,⟨powerIntervalFromScaled (409737545456588151/1000000000000000000:ℚ) (2710879919814,2716045167519), powerIntervalFromScaled (66424534681671823/125000000000000000:ℚ) (3965495364430,3970847952847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5114155447998,5129983641022)⟩,⟨powerIntervalFromScaled (362363930338988151/1000000000000000000:ℚ) (2264881094815,2269791459861), powerIntervalFromScaled (61509518446071823/125000000000000000:ℚ) (3543681501758,3549046759584)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5901771613725,5916130971353), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6201739540962,6215408562943)⟩,⟨powerIntervalFromScaled (317044439245709201/1000000000000000000:ℚ) (1862761453273,1867332205704), powerIntervalFromScaled (377825180886564319/1000000000000000000:ℚ) (2407643831095,2412648634702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12025748897/17131648000:ℚ) (4639799201873,4656247489846), powerIntervalFromScaled (74201371697/102789888000:ℚ) (4930166016854,4946259853179)⟩,⟨powerIntervalFromScaled (443959310222109201/1000000000000000000:ℚ) (3048429222037,3053714975069), powerIntervalFromScaled (504022422071764319/1000000000000000000:ℚ) (3670245891489,3675614663655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5114155447998,5129983641022), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5447893314474,5463162651221)⟩,⟨powerIntervalFromScaled (392269030417909201/1000000000000000000:ℚ) (2543480876191,2548564051225), powerIntervalFromScaled (456586797459264319/1000000000000000000:ℚ) (3176108063660,3181424835911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6201739540962,6215408562943), powerIntervalFromScaled (878544601/1070728000:ℚ) (6509740852228,6522631649482)⟩,⟨powerIntervalFromScaled (157147117109499379/500000000000000000:ℚ) (1839169646169,1843716780027), powerIntervalFromScaled (74657951568271719/200000000000000000:ℚ) (2365479869846,2370458101119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74201371697/102789888000:ℚ) (4930166016854,4946259853179), powerIntervalFromScaled (19062062503/25697472000:ℚ) (5230057797865,5245702942997)⟩,⟨powerIntervalFromScaled (220993552433749379/500000000000000000:ℚ) (3028638062634,3033918317237), powerIntervalFromScaled (100089422050431719/200000000000000000:ℚ) (3632220128118,3637588523483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5447893314474,5463162651221), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5793033498416,5807625971451)⟩,⟨powerIntervalFromScaled (192897401011049379/500000000000000000:ℚ) (2482302428960,2487351652028), powerIntervalFromScaled (89734876098031719/200000000000000000:ℚ) (3095910107881,3101208290242)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6509740852228,6522631649482), powerIntervalFromScaled (431016251/513949440:ℚ) (6825806111792,6837828679467)⟩,⟨powerIntervalFromScaled (308357835672082913/1000000000000000000:ℚ) (1788571772724,1793066754098), powerIntervalFromScaled (365584612627079593/1000000000000000000:ℚ) (2294391342057,2299322278587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19062062503/25697472000:ℚ) (5230057797865,5245702942997), powerIntervalFromScaled (26098376109/34263296000:ℚ) (5539518714112,5554617913463)⟩,⟨powerIntervalFromScaled (436678912272482913/1000000000000000000:ℚ) (2975573312732,2980837890263), powerIntervalFromScaled (493552918063379593/1000000000000000000:ℚ) (3559250839630,3564616880699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5793033498416,5807625971451), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6149631009097,6163424832132)⟩,⟨powerIntervalFromScaled (375798220405582913/1000000000000000000:ℚ) (2388770881946,2393763925895), powerIntervalFromScaled (437255348008279593/1000000000000000000:ℚ) (2981321425999,2986587767945)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6825806111792,6837828679467), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7149965328527,7161027578276)⟩,⟨powerIntervalFromScaled (149631438075740517/500000000000000000:ℚ) (1711924938074,1716336917119), powerIntervalFromScaled (44342683860702113/125000000000000000:ℚ) (2195522392811,2200382185669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26098376109/34263296000:ℚ) (5539518714112,5554617913463), powerIntervalFromScaled (40171003321/51394944000:ℚ) (5858591961164,5873045000753)⟩,⟨powerIntervalFromScaled (214030566951890517/500000000000000000:ℚ) (2890058473543,2895294871420), powerIntervalFromScaled (60421276331702113/125000000000000000:ℚ) (3452336824593,3457695463022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6149631009097,6163424832132), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6517739595583,6530609276067)⟩,⟨powerIntervalFromScaled (181152353186190517/500000000000000000:ℚ) (2264339574396,2269249556730), powerIntervalFromScaled (52794872644389613/125000000000000000:ℚ) (2833911214711,2839127109520)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7149965328527,7161027578276), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7822683021414,7831540190783)⟩,⟨powerIntervalFromScaled (126555405509671109/500000000000000000:ℚ) (1339879205228,1343812466258), powerIntervalFromScaled (357010861711530903/1000000000000000000:ℚ) (2216100738297,2220975864790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40171003321/51394944000:ℚ) (5858591961164,5873045000753), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6525743635087,6538592139657)⟩,⟨powerIntervalFromScaled (191202808065971109/500000000000000000:ℚ) (2450464736341,2455495423541), powerIntervalFromScaled (486148198447830903/1000000000000000000:ℚ) (3481402052441,3486763175083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6517739595583,6530609276067), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7288699058344,7299329494670)⟩,⟨powerIntervalFromScaled (153165940315321109/500000000000000000:ℚ) (1771406419997,1775883236829), powerIntervalFromScaled (420233435005930903/1000000000000000000:ℚ) (2813071023683,2818278897086)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7822683021414,7831540190783), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (172710848929412769/500000000000000000:ℚ) (2111653148254,2116447507162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6525743635087,6538592139657), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (237557818245762769/500000000000000000:ℚ) (3366428392090,3371777589933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7288699058344,7299329494670), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199410047082912769/500000000000000000:ℚ) (2605863023560,2610978607808)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (390421959949/1250000000000:ℚ) (1822443016273,1826973137210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13272638279437,13290046645993)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45092123506871531/200000000000000000:ℚ) (1131270293686,1134871232138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15138084632855,15167171260347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3890271260347/10000000000000:ℚ) (2512787467813,2517853880714)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15344509812859,15374957107434)⟩,⟨powerIntervalFromScaled (109247252660371109/500000000000000000:ℚ) (1080502922049,1084014844456), powerIntervalFromScaled (354123105307630903/1000000000000000000:ℚ) (2189925729052,2194781303065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13272638279437,13290046645993), powerIntervalFromScaled (1189015421/1007744000:ℚ) (14294484396471,14318148672151)⟩,⟨powerIntervalFromScaled (54074329020671109/500000000000000000:ℚ) (386196823477,388033824411), powerIntervalFromScaled (248442261779330903/1000000000000000000:ℚ) (1303878931810,1307758454135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15138084632855,15167171260347), powerIntervalFromScaled (10750315417/8565824000:ℚ) (16333845731398,16370991012565)⟩,⟨powerIntervalFromScaled (147346646691571109/500000000000000000:ℚ) (1673818378439,1678187240106), powerIntervalFromScaled (453726495820730903/1000000000000000000:ℚ) (3147042005311,3152352385293)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15344509812859,15374957107434), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16346905110845,16384140712647)⟩,⟨powerIntervalFromScaled (271211684904682913/1000000000000000000:ℚ) (1482351417693,1486483841023), powerIntervalFromScaled (52544519166189613/125000000000000000:ℚ) (2814272906689,2819481248802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1189015421/1007744000:ℚ) (14294484396471,14318148672151), powerIntervalFromScaled (31343332393/25697472000:ℚ) (15357138335437,15387669293721)⟩,⟨powerIntervalFromScaled (166209143265882913/1000000000000000000:ℚ) (724180788300,726958650042), powerIntervalFromScaled (40088626429614613/125000000000000000:ℚ) (1894344336135,1898946025442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/8565824000:ℚ) (16333845731398,16370991012565), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17578558341263,17624525621310)⟩,⟨powerIntervalFromScaled (370145276758582913/1000000000000000000:ℚ) (2336385661416,2341344918778), powerIntervalFromScaled (68049330524477113/125000000000000000:ℚ) (4108201479253,4113534598742)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16346905110845,16384140712647), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16860896151953,16901724832785)⟩,⟨powerIntervalFromScaled (172933955125849379/500000000000000000:ℚ) (2115645030712,2120442612739), powerIntervalFromScaled (85651239043211719/200000000000000000:ℚ) (2891985337751,2897222410832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31343332393/25697472000:ℚ) (15357138335437,15387669293721), powerIntervalFromScaled (42473402629/34263296000:ℚ) (15903836398766,15938035091463)⟩,⟨powerIntervalFromScaled (123445616355449379/500000000000000000:ℚ) (1291987441488,1295848895998), powerIntervalFromScaled (66377444216771719/200000000000000000:ℚ) (1991713594073,1996405877823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17578558341263,17624525621310), powerIntervalFromScaled (22616024897/17131648000:ℚ) (18219355215730,18270026383325)⟩,⟨powerIntervalFromScaled (234516616646749379/500000000000000000:ℚ) (3303566605889,3308906874352), powerIntervalFromScaled (113017270054011719/200000000000000000:ℚ) (4338635427355,4343921953507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16860896151953,16901724832785), powerIntervalFromScaled (331943657/256974720:ℚ) (17383442330073,17427998780288)⟩,⟨powerIntervalFromScaled (369294910735309201/1000000000000000000:ℚ) (2328537273941,2333491322669), powerIntervalFromScaled (455422220287864319/1000000000000000000:ℚ) (3164263558653,3169577773077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42473402629/34263296000:ℚ) (15903836398766,15938035091463), powerIntervalFromScaled (64733543101/51394944000:ℚ) (16460817461629,16498842956504)⟩,⟨powerIntervalFromScaled (273588935416609201/1000000000000000000:ℚ) (1501398566484,1505556056253), powerIntervalFromScaled (362506637909464319/1000000000000000000:ℚ) (2266186124456,2271097411039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22616024897/17131648000:ℚ) (18219355215730,18270026383325), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18872489529508,18928063318731)⟩,⟨powerIntervalFromScaled (505140817113009201/1000000000000000000:ℚ) (3682166455253,3687535226974), powerIntervalFromScaled (605428674132164319/1000000000000000000:ℚ) (4799170952331,4804311766701)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17383442330073,17427998780288), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17914563009245,17962983454837)⟩,⟨powerIntervalFromScaled (97790027597475783/250000000000000000:ℚ) (2532968677012,2538046172359), powerIntervalFromScaled (60132560647746823/125000000000000000:ℚ) (3428229671813,3433585979168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64733543101/51394944000:ℚ) (16460817461629,16498842956504), powerIntervalFromScaled (131513964517/102789888000:ℚ) (17028107778158,17070121217613)⟩,⟨powerIntervalFromScaled (74724405886375783/250000000000000000:ℚ) (1708869061674,1713277629055), powerIntervalFromScaled (48971782682446823/125000000000000000:ℚ) (2538788926106,2543869573952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18872489529508,18928063318731), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19537993513544,19598671227364)⟩,⟨powerIntervalFromScaled (135016207583350783/250000000000000000:ℚ) (4060488229348,4065828675208), powerIntervalFromScaled (80578657804334323/125000000000000000:ℚ) (5260507160776,5265437322138)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17914563009245,17962983454837), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18183344775785,18233748779564)⟩,⟨powerIntervalFromScaled (428162526241454739/1000000000000000000:ℚ) (2891060001577,2896296750639), powerIntervalFromScaled (238923773180945103/500000000000000000:ℚ) (3394784513792,3400137177299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131513964517/102789888000:ℚ) (17028107778158,17070121217613), powerIntervalFromScaled (265074807349/205579776000:ℚ) (17315627015969,17359695498147)⟩,⟨powerIntervalFromScaled (339517003132754739/1000000000000000000:ℚ) (2059054264050,2063805116985), powerIntervalFromScaled (195221109110095103/500000000000000000:ℚ) (2526170645030,2531244433557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19537993513544,19598671227364), powerIntervalFromScaled (47091039899/34263296000:ℚ) (19875394084787,19938700044315)⟩,⟨powerIntervalFromScaled (590505576671354739/1000000000000000000:ℚ) (4627103246020,4632306390868), powerIntervalFromScaled (324171336418495103/500000000000000000:ℚ) (5304898884973,5309805580073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18183344775785,18233748779564), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (438316772019688151/1000000000000000000:ℚ) (2991914933356,2997184484708), powerIntervalFromScaled (489077883528617433/1000000000000000000:ℚ) (3512137853095,3517501217794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265074807349/205579776000:ℚ) (17315627015969,17359695498147), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199)⟩,⟨powerIntervalFromScaled (351544996038088151/1000000000000000000:ℚ) (2166640725666,2171478522412), powerIntervalFromScaled (403597715537417433/1000000000000000000:ℚ) (2651658194367,2656796180491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47091039899/34263296000:ℚ) (19875394084787,19938700044315), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (607521702919888151/1000000000000000000:ℚ) (4823462711130,4828593993939), powerIntervalFromScaled (666596376613117433/1000000000000000000:ℚ) (5524818528302,5529601070913)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18727363019331,18781838203877)⟩,⟨powerIntervalFromScaled (7001073259769749/15625000000000000:ℚ) (3089797783763,3095094425983), powerIntervalFromScaled (99981813921335673/200000000000000000:ℚ) (3626508574290,3631876863057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199), powerIntervalFromScaled (269168563979/205579776000:ℚ) (17898429684431,17946731664696)⟩,⟨powerIntervalFromScaled (5675223149569749/15625000000000000:ℚ) (2272660884806,2277576727283), powerIntervalFromScaled (83279683137715673/200000000000000000:ℚ) (2775593484742,2780786365139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20559512059176,20628228650943)⟩,⟨powerIntervalFromScaled (19507214135767623/31250000000000000:ℚ) (5018774131564,5023822372307), powerIntervalFromScaled (136909622862655673/200000000000000000:ℚ) (5743837129006,5748483343405)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18727363019331,18781838203877), powerIntervalFromScaled (1017399767/755808000:ℚ) (19002604198121,19059167379882)⟩,⟨powerIntervalFromScaled (457415464135747921/1000000000000000000:ℚ) (3184544664177,3189863219013), powerIntervalFromScaled (510338012983403589/1000000000000000000:ℚ) (3737721637118,3743089667355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269168563979/205579776000:ℚ) (17898429684431,17946731664696), powerIntervalFromScaled (135607721147/102789888000:ℚ) (18193719466554,18244200406764)⟩,⟨powerIntervalFromScaled (374522130645747921/1000000000000000000:ℚ) (2376913395990,2381898940399), powerIntervalFromScaled (428841315671603589/1000000000000000000:ℚ) (2897767740590,2903006828679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20559512059176,20628228650943), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20906237253895,20977736856569)⟩,⟨powerIntervalFromScaled (640630368120247921/1000000000000000000:ℚ) (5212834863614,5217789617243), powerIntervalFromScaled (702194960652103589/1000000000000000000:ℚ) (5961743874300,5966242370267)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19002604198121,19059167379882), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19280003193821,19338689558946)⟩,⟨powerIntervalFromScaled (93270872383433021/200000000000000000:ℚ) (3275999606603,3281335410866), powerIntervalFromScaled (20814468252351971/40000000000000000:ℚ) (3845609692252,3850972858354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135607721147/102789888000:ℚ) (18193719466554,18244200406764), powerIntervalFromScaled (91087440203/68526592000:ℚ) (18491605747800,18544307456027)⟩,⟨powerIntervalFromScaled (77093177752093021/200000000000000000:ℚ) (2479206953925,2484254401084), powerIntervalFromScaled (17636939840675971/40000000000000000:ℚ) (3017981651714,3023258867668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20906237253895,20977736856569), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21256078405652,21330413229157)⟩,⟨powerIntervalFromScaled (131343533498913021/200000000000000000:ℚ) (5405449347292,5410300894468), powerIntervalFromScaled (28781362933195971/40000000000000000:ℚ) (6178334830369,6182674994524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2699088424735,2715427625455), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19280003193821,19338689558946), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19559562324133,19620407243870)⟩,⟨powerIntervalFromScaled (237441358270828563/500000000000000000:ℚ) (3364014261354,3369363148094), powerIntervalFromScaled (105995444363611757/200000000000000000:ℚ) (3950012795571,3955367050667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91087440203/68526592000:ℚ) (18491605747800,18544307456027), powerIntervalFromScaled (68827299731/51394944000:ℚ) (18792091653650,18847056186908)⟩,⟨powerIntervalFromScaled (198021485969778563/500000000000000000:ℚ) (2579359635026,2584461719332), powerIntervalFromScaled (90528423224371757/200000000000000000:ℚ) (3136044791329,3141352650870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21256078405652,21330413229157), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21609039347236,21686261909435)⟩,⟨powerIntervalFromScaled (336245118862378563/500000000000000000:ℚ) (5596428723684,5601168060900), powerIntervalFromScaled (147312537674911757/200000000000000000:ℚ) (6393412585227,6397584571756)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19559562324133,19620407243870), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19841283893776,19904322923596)⟩,⟨powerIntervalFromScaled (120749482508269071/250000000000000000:ℚ) (3448447630701,3453805909714), powerIntervalFromScaled (539181707038659183/1000000000000000000:ℚ) (4050778154848,4056119991888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68827299731/51394944000:ℚ) (18792091653650,18847056186908), powerIntervalFromScaled (16315063367/12092928000:ℚ) (19095180289980,19152449952910)⟩,⟨powerIntervalFromScaled (101562715746194071/250000000000000000:ℚ) (2677198327043,2682348304243), powerIntervalFromScaled (463994409970059183/1000000000000000000:ℚ) (3251775107912,3257106710055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21609039347236,21686261909435), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21965123886868,22045287011911)⟩,⟨powerIntervalFromScaled (171986408085844071/250000000000000000:ℚ) (5785590492174,5790209321347), powerIntervalFromScaled (753278115870159183/1000000000000000000:ℚ) (6606785927571,6610780648410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19841283893776,19904322923596), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20125170194646,20190439073387)⟩,⟨powerIntervalFromScaled (122674367101795279/250000000000000000:ℚ) (3529165834197,3534530271933), powerIntervalFromScaled (10959447616856787/20000000000000000:ℚ) (4147759905113,4153086337335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16315063367/12092928000:ℚ) (19095180289980,19152449952910), powerIntervalFromScaled (46567159259/34263296000:ℚ) (19400874743328,19460492086909)⟩,⟨powerIntervalFromScaled (104021777006895279/250000000000000000:ℚ) (2772558232733,2777749866684), powerIntervalFromScaled (9499553643900787/20000000000000000:ℚ) (3364998479708,3370347493586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21965123886868,22045287011911), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22324335808553,22407492625236)⟩,⟨powerIntervalFromScaled (175770366929095279/250000000000000000:ℚ) (5972758202399,5977248919976), powerIntervalFromScaled (15393554720554787/20000000000000000:ℚ) (6818269557109,6822078671638)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20125170194646,20190439073387), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20411223505970,20478758154980)⟩,⟨powerIntervalFromScaled (248989429237649331/500000000000000000:ℚ) (3606041902073,3611409700986), powerIntervalFromScaled (139086632451957789/250000000000000000:ℚ) (4240818909471,4246127450309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46567159259/34263296000:ℚ) (19400874743328,19460492086909), powerIntervalFromScaled (281449833869/205579776000:ℚ) (19709178081158,19771185901425)⟩,⟨powerIntervalFromScaled (212774656671749331/500000000000000000:ℚ) (2865282436310,2870509984845), powerIntervalFromScaled (121397326113082789/250000000000000000:ℚ) (3475548322777,3480908973655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22324335808553,22407492625236), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22686678872409,22772882812556)⟩,⟨powerIntervalFromScaled (358947709932999331/500000000000000000:ℚ) (6157761176618,6162116862267), powerIntervalFromScaled (196439748891357789/250000000000000000:ℚ) (7027683822598,7031299726908)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20411223505970,20478758154980), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20699446094457,20769282616759)⟩,⟨powerIntervalFromScaled (50483968488544209/100000000000000000:ℚ) (3678955593682,3684324371068), powerIntervalFromScaled (564301504852683147/1000000000000000000:ℚ) (4329822582694,4335111225159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281449833869/205579776000:ℚ) (19709178081158,19771185901425), powerIntervalFromScaled (35437089023/25697472000:ℚ) (20020093352115,20084534688899)⟩,⟨powerIntervalFromScaled (43463514240424209/100000000000000000:ℚ) (2955221523490,2960479723508), powerIntervalFromScaled (495826712066683147/1000000000000000000:ℚ) (3583265245080,3588632299642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22686678872409,22772882812556), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23052156814994,23141461611865)⟩,⟨powerIntervalFromScaled (73238522152934209/100000000000000000:ℚ) (6340434258826,6344648663736), powerIntervalFromScaled (801519404363283147/1000000000000000000:ℚ) (7234854484324,7238270300072)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20699446094457,20769282616759), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20989840214451,21062014893905)⟩,⟨powerIntervalFromScaled (102255517475387669/200000000000000000:ℚ) (3747793238432,3753161004778), powerIntervalFromScaled (11436694362467139/20000000000000000:ℚ) (4414644735265,4419911930838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35437089023/25697472000:ℚ) (20020093352115,20084534688899), powerIntervalFromScaled (95181196833/68526592000:ℚ) (20333623586274,20400541721956)⟩,⟨powerIntervalFromScaled (88668462628547669/200000000000000000:ℚ) (3042233247613,3047517299476), powerIntervalFromScaled (10113748018569139/20000000000000000:ℚ) (3687996740438,3693365491435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23052156814994,23141461611865), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23420773349632,23513233036342)⟩,⟨powerIntervalFromScaled (149309731886127669/200000000000000000:ℚ) (6520617587458,6524685122298), powerIntervalFromScaled (16339130647341139/20000000000000000:ℚ) (7439612498238,7442822061159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20989840214451,21062014893905), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21282408108074,21356957408555)⟩,⟨powerIntervalFromScaled (258645129114834777/500000000000000000:ℚ) (3812447597050,3817812733938), powerIntervalFromScaled (289471820051679763/500000000000000000:ℚ) (4495165435957,4500410073006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95181196833/68526592000:ℚ) (20333623586274,20400541721956), powerIntervalFromScaled (143795234407/102789888000:ℚ) (20649771795391,20719210253667)⟩,⟨powerIntervalFromScaled (225834297705984777/500000000000000000:ℚ) (3126182235649,3131487786960), powerIntervalFromScaled (257584462307279763/500000000000000000:ℚ) (3789596917205,3794963167519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23420773349632,23513233036342), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23792532166723,23888201074687)⟩,⟨powerIntervalFromScaled (380191785873884777/500000000000000000:ℚ) (6698156389061,6702072111619), powerIntervalFromScaled (416034003358279763/500000000000000000:ℚ) (7641793819392,7644791667466)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21282408108074,21356957408555), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21577152005374,21654112569959)⟩,⟨powerIntervalFromScaled (522875439888685147/1000000000000000000:ℚ) (3872817741360,3878178978930), powerIntervalFromScaled (292812898463523427/500000000000000000:ℚ) (4571270891234,4576492273002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143795234407/102789888000:ℚ) (20649771795391,20719210253667), powerIntervalFromScaled (289637347129/205579776000:ℚ) (20968540973138,21040543517805)⟩,⟨powerIntervalFromScaled (459611808620385147/1000000000000000000:ℚ) (3206939728968,3212262857797), powerIntervalFromScaled (262134445855823427/500000000000000000:ℚ) (3887926257359,3893286303535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23792532166723,23888201074687), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24167436934051,24266369691447)⟩,⟨powerIntervalFromScaled (773887845753585147/1000000000000000000:ℚ) (6872900790570,6876660393112), powerIntervalFromScaled (423425754537923427/500000000000000000:ℚ) (7841239222560,7844020583884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21577152005374,21654112569959), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21874074124461,21953482774622)⟩,⟨powerIntervalFromScaled (528030922748882113/1000000000000000000:ℚ) (3928808951013,3934165345024), powerIntervalFromScaled (591878767877270927/1000000000000000000:ℚ) (4642853340080,4648051162240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289637347129/205579776000:ℚ) (20968540973138,21040543517805), powerIntervalFromScaled (24307018787/17131648000:ℚ) (21289934095343,21364544729098)⟩,⟨powerIntervalFromScaled (467169819525282113/1000000000000000000:ℚ) (3284383354576,3289720552175), powerIntervalFromScaled (532984963324870927/1000000000000000000:ℚ) (3982851402391,3988202017681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24167436934051,24266369691447), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24545491297089,24647742827336)⟩,⟨powerIntervalFromScaled (787059415616582113/1000000000000000000:ℚ) (7044705648248,7048305444606), powerIntervalFromScaled (861304773148670927/1000000000000000000:ℚ) (8037794138305,8040354918681)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21874074124461,21953482774622), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22173176671654,22255070406459)⟩,⟨powerIntervalFromScaled (13318863577115847/25000000000000000:ℚ) (3980332625872,3985683534362), powerIntervalFromScaled (597700183051337637/1000000000000000000:ℚ) (4709810963027,4714985290838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24307018787/17131648000:ℚ) (21289934095343,21364544729098), powerIntervalFromScaled (293731103759/205579776000:ℚ) (21613954120223,21691217083468)⟩,⟨powerIntervalFromScaled (11858513504320847/25000000000000000:ℚ) (3358396923243,3363745076306), powerIntervalFromScaled (541314850752237637/1000000000000000000:ℚ) (4074244962920,4079583379884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24545491297089,24647742827336), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24926698879288,25032324399550)⟩,⟨powerIntervalFromScaled (19997406508685847/25000000000000000:ℚ) (7213430391542,7216867303963), powerIntervalFromScaled (875425582360437637/1000000000000000000:ℚ) (8231308502890,8233645273159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22173176671654,22255070406459), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22474461841609,22558877836937)⟩,⟨powerIntervalFromScaled (268522090556962461/500000000000000000:ℚ) (4027306212971,4032651272541), powerIntervalFromScaled (150771930294983163/250000000000000000:ℚ) (4772047804354,4777199049423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293731103759/205579776000:ℚ) (21613954120223,21691217083468), powerIntervalFromScaled (147888991037/102789888000:ℚ) (21940603988604,22020563758281)⟩,⟨powerIntervalFromScaled (240560962985412461/500000000000000000:ℚ) (3428870251523,3434226624009), powerIntervalFromScaled (137314078328583163/250000000000000000:ℚ) (4161985349484,4167309242171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24926698879288,25032324399550), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25311063282373,25420118302070)⟩,⟨powerIntervalFromScaled (406198200938662461/500000000000000000:ℚ) (7378938880362,7382210426130), powerIntervalFromScaled (222302941923308163/250000000000000000:ℚ) (8421636620709,8423746603835)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22474461841609,22558877836937), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22777931817462,22864907425217)⟩,⟨powerIntervalFromScaled (540897759182263117/1000000000000000000:ℚ) (4069653147093,4074992248818), powerIntervalFromScaled (4864312860676221/8000000000000000:ℚ) (4829473706547,4834602603211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147888991037/102789888000:ℚ) (21940603988604,22020563758281), powerIntervalFromScaled (99274953463/68526592000:ℚ) (22269886624150,22352587912573)⟩,⟨powerIntervalFromScaled (487511973881763117/1000000000000000000:ℚ) (3495699005085,3501061219650), powerIntervalFromScaled (4454457250561021/8000000000000000:ℚ) (4245956622244,4251264087979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25311063282373,25420118302070), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25698588086620,25811128405969)⟩,⟨powerIntervalFromScaled (824557903258663117/1000000000000000000:ℚ) (7541099274492,7544203552332), powerIntervalFromScaled (7221289645277821/8000000000000000:ℚ) (8608637038017,8610518095952)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22777931817462,22864907425217), powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295)⟩,⟨powerIntervalFromScaled (108862648012172221/200000000000000000:ℚ) (4107302804265,4112636069241), powerIntervalFromScaled (612552112264821829/1000000000000000000:ℚ) (4882004256335,4887111837668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99274953463/68526592000:ℚ) (22269886624150,22352587912573), powerIntervalFromScaled (18741983669/12848736000:ℚ) (22601804933578,22687292687289)⟩,⟨powerIntervalFromScaled (98701744145932221/200000000000000000:ℚ) (3558784561258,3564150580315), powerIntervalFromScaled (563965229164221829/1000000000000000000:ℚ) (4326048357787,4331337898599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25698588086620,25811128405969), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26089276851141,26205358559704)⟩,⟨powerIntervalFromScaled (167275773395332221/200000000000000000:ℚ) (7699783913961,7702719590257), powerIntervalFromScaled (915771816405721829/1000000000000000000:ℚ) (8792172426946,8793823047272)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23083588770951,23173161518295), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23701472241608,23796352546822)⟩,⟨powerIntervalFromScaled (129759336196201307/250000000000000000:ℚ) (3831299557966,3836663625863), powerIntervalFromScaled (129579111533979511/200000000000000000:ℚ) (5299547626926,5304457179588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18741983669/12848736000:ℚ) (22601804933578,22687292687289), powerIntervalFromScaled (50660915889/34263296000:ℚ) (23273560117493,23364756572666)⟩,⟨powerIntervalFromScaled (117714740261876307/250000000000000000:ℚ) (3322396144281,3327739268972), powerIntervalFromScaled (120947192050859511/200000000000000000:ℚ) (4791139845730,4796283771953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26089276851141,26205358559704), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26880160393228,27003494299159)⟩,⟨powerIntervalFromScaled (204901538200951307/250000000000000000:ℚ) (7474938468703,7478111610963), powerIntervalFromScaled (193721946580719511/200000000000000000:ℚ) (9544127871403,9544777312447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23701472241608,23796352546822), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24328129404507,24428469460340)⟩,⟨powerIntervalFromScaled (522331694423001519/1000000000000000000:ℚ) (3866927226984,3872288905787), powerIntervalFromScaled (32757835175511549/50000000000000000:ℚ) (5386663093099,5391525152414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50660915889/34263296000:ℚ) (23273560117493,23364756572666), powerIntervalFromScaled (77014812991/51394944000:ℚ) (23955892463169,24052980188613)⟩,⟨powerIntervalFromScaled (479540482011501519/1000000000000000000:ℚ) (3412394232870,3417748874558), powerIntervalFromScaled (30880388816876549/50000000000000000:ℚ) (4941064382354,4946147015329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26880160393228,27003494299159), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27683741968363,27814555866625)⟩,⟨powerIntervalFromScaled (840200509585001519/1000000000000000000:ℚ) (7751308869413,7754188771332), powerIntervalFromScaled (49688267206936549/50000000000000000:ℚ) (9908921077113,9909053293610)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24328129404507,24428469460340), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24963577236335,25069530610577)⟩,⟨powerIntervalFromScaled (261917152925896059/500000000000000000:ℚ) (3883212258221,3888572685328), powerIntervalFromScaled (20644726377850571/31250000000000000:ℚ) (5452640253485,5457464975234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77014812991/51394944000:ℚ) (23955892463169,24052980188613), powerIntervalFromScaled (9180970841/6046464000:ℚ) (24648824635538,24751988033914)⟩,⟨powerIntervalFromScaled (243305305858996059/500000000000000000:ℚ) (3486247620711,3491609123006), powerIntervalFromScaled (2456550728222337/3906250000000000:ℚ) (5073516565847,5078539524469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27683741968363,27814555866625), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28500049314463,28638573264377)⟩,⟨powerIntervalFromScaled (429697781118696059/500000000000000000:ℚ) (8011741945947,8014332369292), powerIntervalFromScaled (31797984670975571/31250000000000000:ℚ) (10257195668876,10257576087127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24963577236335,25069530610577), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25607832543378,25719554167237)⟩,⟨powerIntervalFromScaled (52353070746563411/100000000000000000:ℚ) (3879920168154,3885280856342), powerIntervalFromScaled (332151528503363263/500000000000000000:ℚ) (5497033760510,5501832703514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9180970841/6046464000:ℚ) (24648824635538,24751988033914), powerIntervalFromScaled (13176948551/8565824000:ℚ) (25352379047914,25461804338599)⟩,⟨powerIntervalFromScaled (49205544738593411/100000000000000000:ℚ) (3543463416833,3548828662980), powerIntervalFromScaled (319264037071463263/500000000000000000:ℚ) (5187827782650,5192795182719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28500049314463,28638573264377), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29329109855609,29475576159255)⟩,⟨powerIntervalFromScaled (87717791527843411/100000000000000000:ℚ) (8255424249384,8257732635930), powerIntervalFromScaled (519952628104263263/500000000000000000:ℚ) (10588269953048,10589153918232)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25607832543378,25719554167237), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26922831978330,27046560292003)⟩,⟨powerIntervalFromScaled (226070707003342527/500000000000000000:ℚ) (3130971044271,3136277722012), powerIntervalFromScaled (36647839156443587/50000000000000000:ℚ) (6347674520184,6351883165937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13176948551/8565824000:ℚ) (25352379047914,25461804338599), powerIntervalFromScaled (81108569621/51394944000:ℚ) (26791443023869,26913957940707)⟩,⟨powerIntervalFromScaled (213298032230142527/500000000000000000:ℚ) (2875599150798,2880830422011), powerIntervalFromScaled (35984827399963587/50000000000000000:ℚ) (6180375918553,6184714537390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29329109855609,29475576159255), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31025598695955,31188655479214)⟩,⟨powerIntervalFromScaled (412134572614892527/500000000000000000:ℚ) (7537236087856,7540344410068), powerIntervalFromScaled (57358315092498587/50000000000000000:ℚ) (12220922106664,12224502314497)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26922831978330,27046560292003), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (218451598916387231/500000000000000000:ℚ) (2977809430679,2983074696523), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81108569621/51394944000:ℚ) (26791443023869,26913957940707), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (211882151193337231/500000000000000000:ℚ) (2847716570908,2852937656195), powerIntervalFromScaled (183238504259647973/250000000000000000:ℚ) (6347639474416,6351848148074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31025598695955,31188655479214), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (423589934797637231/500000000000000000:ℚ) (7845687590265,7848464038179), powerIntervalFromScaled (296848380684522973/250000000000000000:ℚ) (12851981804314,12856692225160)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T16Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T16Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T16Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T16Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T16Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T16Pack4Fast.wy smallRowParametersB6T16Pack4Fast.wz smallRowParametersB6T16Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T17Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(6753542273129/8000000000000:ℚ),(6478694273129/8000000000000:ℚ),(-124051/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (177275061544955673/200000000000000000:ℚ) (8382364866131,8384522161590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929), powerIntervalFromScaled (51477517/151161600:ℚ) (965655369886,976113678740)⟩,⟨powerIntervalFromScaled (777750926567188151/1000000000000000000:ℚ) (6923150119575,6926863622686), powerIntervalFromScaled (109001211877259323/125000000000000000:ℚ) (8184363021799,8186754750460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1300659289351,1312942608799)⟩,⟨powerIntervalFromScaled (744068033561288151/1000000000000000000:ℚ) (6488944467959,6493038351360), powerIntervalFromScaled (104926409048309323/125000000000000000:ℚ) (7740659141298,7743550612276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066)⟩,⟨powerIntervalFromScaled (692798044534588151/1000000000000000000:ℚ) (5845389257132,5849968101394), powerIntervalFromScaled (99982782215246823/125000000000000000:ℚ) (7212981801438,7216419154603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (965655369886,976113678740), powerIntervalFromScaled (837540147/2141456000:ℚ) (1304017315039,1316316706435)⟩,⟨powerIntervalFromScaled (806953624896509201/1000000000000000000:ℚ) (7306727618412,7310071985865), powerIntervalFromScaled (179379634989791719/200000000000000000:ℚ) (8528349002151,8530329080792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1300659289351,1312942608799), powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713)⟩,⟨powerIntervalFromScaled (773737963668709201/1000000000000000000:ℚ) (6870953522984,6874714901228), powerIntervalFromScaled (172679556600491719/200000000000000000:ℚ) (8066385099091,8068913206260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066), powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257)⟩,⟨powerIntervalFromScaled (709365607714309201/1000000000000000000:ℚ) (6051019069375,6055453669455), powerIntervalFromScaled (162466243704291719/200000000000000000:ℚ) (7378072740747,7381345166096)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1304017315039,1316316706435), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1493868611362,1507014441415)⟩,⟨powerIntervalFromScaled (841439259477282913/1000000000000000000:ℚ) (7768033526310,7770895216818), powerIntervalFromScaled (886156966345979593/1000000000000000000:ℚ) (8379344263989,8381505187412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1817347929535,1831685081651)⟩,⟨powerIntervalFromScaled (808972195453682913/1000000000000000000:ℚ) (7333482491631,7336799998743), powerIntervalFromScaled (853081456087779593/1000000000000000000:ℚ) (7925773547876,7928460910989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756)⟩,⟨powerIntervalFromScaled (737445478743182913/1000000000000000000:ℚ) (6404625909483,6408788835586), powerIntervalFromScaled (788896921552479593/1000000000000000000:ℚ) (7068779853465,7072356765851)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1493868611362,1507014441415), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1697700392366,1711630735533)⟩,⟨powerIntervalFromScaled (422101280212890517/500000000000000000:ℚ) (7805382585317,7808203417386), powerIntervalFromScaled (110991902616077113/125000000000000000:ℚ) (8403955207454,8406086525209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1817347929535,1831685081651), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2010385894024,2025303541951)⟩,⟨powerIntervalFromScaled (406417639891990517/500000000000000000:ℚ) (7384771414280,7388037033139), powerIntervalFromScaled (106948411138914613/125000000000000000:ℚ) (7959856065013,7962505157657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659)⟩,⟨powerIntervalFromScaled (366873912056590517/500000000000000000:ℚ) (6357699351222,6361900003010), powerIntervalFromScaled (98029307959127113/125000000000000000:ℚ) (7007745090613,7011379786776)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1697700392366,1711630735533), powerIntervalFromScaled (23349223213/51394944000:ℚ) (1804903247129,1819199826250)⟩,⟨powerIntervalFromScaled (427172423736321109/500000000000000000:ℚ) (7942951493343,7945619594368), powerIntervalFromScaled (87707098921183707/100000000000000000:ℚ) (8253952084767,8256262206964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2010385894024,2025303541951), powerIntervalFromScaled (3346182189/6852659200:ℚ) (2110854386244,2126039704071)⟩,⟨powerIntervalFromScaled (411830429845271109/500000000000000000:ℚ) (7529100111195,7532216941527), powerIntervalFromScaled (84580243904603707/100000000000000000:ℚ) (7827032605731,7829829634234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2939619324976,2956251409956)⟩,⟨powerIntervalFromScaled (370319844551021109/500000000000000000:ℚ) (6445251116477,6449380977995), powerIntervalFromScaled (76687054525243707/100000000000000000:ℚ) (6781919638112,6785761343331)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (716943233970,725703193549), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (23349223213/51394944000:ℚ) (1804903247129,1819199826250), powerIntervalFromScaled (159992501/342632960:ℚ) (1915653518294,1930297537703)⟩,⟨powerIntervalFromScaled (852823422796372819/1000000000000000000:ℚ) (7922266595880,7924957884770), powerIntervalFromScaled (87530106074306269/100000000000000000:ℚ) (8229595676170,8231934458488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/6852659200:ℚ) (2110854386244,2126039704071), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2213969405417,2229406471433)⟩,⟨powerIntervalFromScaled (822912529423372819/1000000000000000000:ℚ) (7519094815588,7522222091302), powerIntervalFromScaled (84470594683156269/100000000000000000:ℚ) (7812192509540,7815005863716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2939619324976,2956251409956), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432)⟩,⟨powerIntervalFromScaled (735854919623472819/1000000000000000000:ℚ) (6384426902020,6388606128348), powerIntervalFromScaled (76182945295836269/100000000000000000:ℚ) (6716797833379,6720697214804)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1915653518294,1930297537703), powerIntervalFromScaled (24648527087/51394944000:ℚ) (2029967796202,2044939399485)⟩,⟨powerIntervalFromScaled (170075918844567291/200000000000000000:ℚ) (7889076685479,7891805015934), powerIntervalFromScaled (436306502779648639/500000000000000000:ℚ) (8192648304958,8195030362598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2213969405417,2229406471433), powerIntervalFromScaled (17474506987/34263296000:ℚ) (2319740859223,2335413111803)⟩,⟨powerIntervalFromScaled (164266444598207291/200000000000000000:ℚ) (7497979705102,7501128960994), powerIntervalFromScaled (421390708423498639/500000000000000000:ℚ) (7786167182240,7789009067817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3230518932593,3247384463884)⟩,⟨powerIntervalFromScaled (146027017556587291/200000000000000000:ℚ) (6311956097193,6316193037615), powerIntervalFromScaled (377928207395698639/500000000000000000:ℚ) (6639894864106,6643861170565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (24648527087/51394944000:ℚ) (2029967796202,2044939399485), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2147862302455,2163140591914)⟩,⟨powerIntervalFromScaled (52938546128646761/62500000000000000:ℚ) (7843477513884,7846256403380), powerIntervalFromScaled (869010614944030903/1000000000000000000:ℚ) (8143215957165,8145655533611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/34263296000:ℚ) (2319740859223,2335413111803), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203)⟩,⟨powerIntervalFromScaled (51182745295590511/62500000000000000:ℚ) (7465837625555,7469020173982), powerIntervalFromScaled (840033308641930903/1000000000000000000:ℚ) (7749052323631,7751934678671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3230518932593,3247384463884), powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862)⟩,⟨powerIntervalFromScaled (45217738910221761/62500000000000000:ℚ) (6228013949591,6232316223115), powerIntervalFromScaled (748955501304930903/1000000000000000000:ℚ) (6551395226498,6555436942951)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2147862302455,2163140591914), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2394455147027,2410280042949)⟩,⟨powerIntervalFromScaled (166040418012748469/200000000000000000:ℚ) (7616736392390,7619760906726), powerIntervalFromScaled (871228634005170461/1000000000000000000:ℚ) (8173640627021,8176044853290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203), powerIntervalFromScaled (371798021/685265920:ℚ) (2653090287747,2669362471138)⟩,⟨powerIntervalFromScaled (160858769448968469/200000000000000000:ℚ) (7271521242247,7274900737300), powerIntervalFromScaled (843197016437270461/1000000000000000000:ℚ) (7791784988831,7794620726353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862), powerIntervalFromScaled (649651937/1027898880:ℚ) (3694748217400,3711739980151)⟩,⟨powerIntervalFromScaled (140011219268708469/200000000000000000:ℚ) (5935196248919,5939713371009), powerIntervalFromScaled (747861724681670461/1000000000000000000:ℚ) (6537402805154,6541456285584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2394455147027,2410280042949), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2655555088115,2671830955378)⟩,⟨powerIntervalFromScaled (818193541581563691/1000000000000000000:ℚ) (7456098289054,7459290885658), powerIntervalFromScaled (10730224648203713/12500000000000000:ℚ) (7998412573562,8001018115773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2653090287747,2669362471138), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623)⟩,⟨powerIntervalFromScaled (794840897857063691/1000000000000000000:ℚ) (7146832992792,7150334891601), powerIntervalFromScaled (10406930722303713/12500000000000000:ℚ) (7648330657783,7651321529614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3694748217400,3711739980151), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822)⟩,⟨powerIntervalFromScaled (681387620737163691/1000000000000000000:ℚ) (5705082676488,5709753913432), powerIntervalFromScaled (9104858310237463/12500000000000000:ℚ) (6289880986867,6294135267126)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2655555088115,2671830955378), powerIntervalFromScaled (762384863/1284873600:ℚ) (3221744339019,3238604652915)⟩,⟨powerIntervalFromScaled (154699906011286097/200000000000000000:ℚ) (6867856154092,6871620355152), powerIntervalFromScaled (212440305527777149/250000000000000000:ℚ) (7880685497415,7883423160668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277)⟩,⟨powerIntervalFromScaled (151277636384046097/200000000000000000:ℚ) (6646730004366,6650690414853), powerIntervalFromScaled (206609698129827149/250000000000000000:ℚ) (7566278317750,7569356165075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270)⟩,⟨powerIntervalFromScaled (124647955824186097/200000000000000000:ℚ) (5007121290844,5012174801272), powerIntervalFromScaled (178254839964102149/250000000000000000:ℚ) (6096669810430,6101070993945)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3221744339019,3238604652915), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (402757783049162769/500000000000000000:ℚ) (7287685946981,7291049344261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (394206218887112769/500000000000000000:ℚ) (7062429834583,7066012794657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (327602537007462769/500000000000000000:ℚ) (5387244922947,5392106658121)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076)⟩,⟨powerIntervalFromScaled (843701439231/2500000000000:ℚ) (2041011441439,2045746921417), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807)⟩,⟨powerIntervalFromScaled (3909627854193/10000000000000:ℚ) (2531099545257,2536176024063), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517)⟩,⟨powerIntervalFromScaled (1031587477483/10000000000000:ℚ) (360409230204,362160065459), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (590669203398711849/1000000000000000000:ℚ) (4628979106858,4634181621861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (90635485769569097/1000000000000000000:ℚ) (298240063274,299771648061), powerIntervalFromScaled (644331873966611849/1000000000000000000:ℚ) (5256957158180,5261889172620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (355600869557511849/1000000000000000000:ℚ) (2203308086112,2208173713320)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (453519761/377904000:ℚ) (14828724917206,14855796993006)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31017412849375791/100000000000000000:ℚ) (1804005176048,1808516283807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610)⟩,⟨powerIntervalFromScaled (15651289644004327/200000000000000000:ℚ) (240580783670,241892039739), powerIntervalFromScaled (44399204521885791/100000000000000000:ℚ) (3048758063063,3054043905868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86431506392755673/200000000000000000:ℚ) (2930608921992,2935859136031)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14828724917206,14855796993006), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16211244063191,16247543791461)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (146811786067917887/1000000000000000000:ℚ) (603951535652,606428747065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14087296416572,14109663933624)⟩,⟨powerIntervalFromScaled (2468007558094861/20000000000000000:ℚ) (468413797812,470509425925), powerIntervalFromScaled (331236899277017887/1000000000000000000:ℚ) (1986006685642,1990693854637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393)⟩,⟨powerIntervalFromScaled (175802649915682113/1000000000000000000:ℚ) (786140457440,789061516170), powerIntervalFromScaled (8611482189443139/20000000000000000:ℚ) (2914913348889,2920158312927)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16211244063191,16247543791461), powerIntervalFromScaled (32788299559/25697472000:ℚ) (16927372223810,16968670991539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (69060241559337637/1000000000000000000:ℚ) (200370458399,201516292148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14087296416572,14109663933624), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14656846547688,14682812307052)⟩,⟨powerIntervalFromScaled (159525626889362363/1000000000000000000:ℚ) (681978192789,684654118386), powerIntervalFromScaled (135771922197137539/500000000000000000:ℚ) (1485008138094,1489144079066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20380298255563,20447587045354)⟩,⟨powerIntervalFromScaled (139280287950662461/500000000000000000:ℚ) (1541480406611,1545689497688), powerIntervalFromScaled (416951846940837637/1000000000000000000:ℚ) (2780992037690,2786187123075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (32788299559/25697472000:ℚ) (16927372223810,16968670991539), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (737755701135421/8000000000000000:ℚ) (305895990880,307455527240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14656846547688,14682812307052), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886)⟩,⟨powerIntervalFromScaled (1212985877988579/8000000000000000:ℚ) (633126724331,635679867361), powerIntervalFromScaled (53559057383307779/200000000000000000:ℚ) (1455113527339,1459209482916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20380298255563,20447587045354), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702)⟩,⟨powerIntervalFromScaled (60909976774192221/200000000000000000:ℚ) (1756351430991,1760812116681), powerIntervalFromScaled (3582728516264221/8000000000000000:ℚ) (3087501709445,3092797768562)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791), powerIntervalFromScaled (34087603433/25697472000:ℚ) (18409631913093,18461720251723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22886465631999511/200000000000000000:ℚ) (419461075678,421405523889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15832402415806,15866116825833)⟩,⟨powerIntervalFromScaled (29025602885800489/200000000000000000:ℚ) (593845035445,596295467941), powerIntervalFromScaled (66366961489873693/250000000000000000:ℚ) (1436649349353,1440720161365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226)⟩,⟨powerIntervalFromScaled (82398036412626307/250000000000000000:ℚ) (1971596278170,1976270425305), powerIntervalFromScaled (95561686742059511/200000000000000000:ℚ) (3394378009427,3399730625698)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (34087603433/25697472000:ℚ) (18409631913093,18461720251723), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19175867300418,19233754422746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6784259987541549/50000000000000000:ℚ) (538179491779,540477799937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15832402415806,15866116825833), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271)⟩,⟨powerIntervalFromScaled (7002771974833451/50000000000000000:ℚ) (563726551124,566095670669), powerIntervalFromScaled (264575288157198481/1000000000000000000:ℚ) (1429588284588,1433649389845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966)⟩,⟨powerIntervalFromScaled (353674963366401519/1000000000000000000:ℚ) (2185872540799,2190725046430), powerIntervalFromScaled (25341997173641549/50000000000000000:ℚ) (3700300211865,3705668875045)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19175867300418,19233754422746), powerIntervalFromScaled (70124162677/51394944000:ℚ) (19565283688926,19626172980502)⟩,⟨powerIntervalFromScaled (39524308899043977/1000000000000000000:ℚ) (88565466940,89178048523), powerIntervalFromScaled (908558445966549/7812500000000000:ℚ) (429489986830,431466057748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16746104708069,16786124518493)⟩,⟨powerIntervalFromScaled (5240917659911929/31250000000000000:ℚ) (733763444496,736563943573), powerIntervalFromScaled (234214647701556023/1000000000000000000:ℚ) (1196103347992,1199813144276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23285405046637,23376702982247)⟩,⟨powerIntervalFromScaled (407702651205643977/1000000000000000000:ℚ) (2691206507604,2696362910460), powerIntervalFromScaled (15354640039319321/31250000000000000:ℚ) (3536017788618,3541382624296)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (70124162677/51394944000:ℚ) (19565283688926,19626172980502), powerIntervalFromScaled (11795635769/8565824000:ℚ) (19958907572064,20022868219461)⟩,⟨powerIntervalFromScaled (23774867146846059/500000000000000000:ℚ) (116069110628,116825842430), powerIntervalFromScaled (785238770988243/6250000000000000:ℚ) (480892981021,483025918438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16746104708069,16786124518493), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989)⟩,⟨powerIntervalFromScaled (1042169911181757/6250000000000000:ℚ) (727612945285,730398936070), powerIntervalFromScaled (117184081896003941/500000000000000000:ℚ) (1197250465128,1200962140417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23285405046637,23376702982247), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904)⟩,⟨powerIntervalFromScaled (209780935032396059/500000000000000000:ℚ) (2806496705650,2811702001936), powerIntervalFromScaled (1576860498132559/3125000000000000:ℚ) (3676351092879,3681719871859)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (19958907572064,20022868219461), powerIntervalFromScaled (71423466551/51394944000:ℚ) (20356745162503,20423846849436)⟩,⟨powerIntervalFromScaled (2766229111835249/50000000000000000:ℚ) (144855771021,145753082511), powerIntervalFromScaled (67366162613313263/500000000000000000:ℚ) (532659273525,534942050546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17370558318789,17415021966472)⟩,⟨powerIntervalFromScaled (83075081534886737/500000000000000000:ℚ) (723804867848,726581837782), powerIntervalFromScaled (11744324528764751/50000000000000000:ℚ) (1201126124212,1204844136057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470)⟩,⟨powerIntervalFromScaled (21558798591795249/50000000000000000:ℚ) (2920876127994,2926123101004), powerIntervalFromScaled (258799746665013263/500000000000000000:ℚ) (3815782258776,3821147216451)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (71423466551/51394944000:ℚ) (20356745162503,20423846849436), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20758802625190,20829115529312)⟩,⟨powerIntervalFromScaled (6284750008243411/100000000000000000:ℚ) (174558042225,175591576781), powerIntervalFromScaled (71788178983383191/500000000000000000:ℚ) (584579457009,587005117870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17370558318789,17415021966472), powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058)⟩,⟨powerIntervalFromScaled (82960001979316809/500000000000000000:ℚ) (722338500055,725111988548), powerIntervalFromScaled (23577118428896589/100000000000000000:ℚ) (1207750349201,1211479149143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470), powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475)⟩,⟨powerIntervalFromScaled (44254356338153411/100000000000000000:ℚ) (3034218014098,3039499837981), powerIntervalFromScaled (265179675891533191/500000000000000000:ℚ) (3954180128473,3959533943651)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20758802625190,20829115529312), powerIntervalFromScaled (57037467/40309760:ℚ) (21165086078147,21238680867888)⟩,⟨powerIntervalFromScaled (8764645042052939/125000000000000000:ℚ) (204872528031,206037430677), powerIntervalFromScaled (7608442035868587/50000000000000000:ℚ) (636462514339,639024212160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18007305844691,18056408603749)⟩,⟨powerIntervalFromScaled (8302919284826413/50000000000000000:ℚ) (723220031788,725995613729), powerIntervalFromScaled (29627971776309561/125000000000000000:ℚ) (1217148922916,1220892938215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123)⟩,⟨powerIntervalFromScaled (56707909671065439/125000000000000000:ℚ) (3146400542355,3151710776862), powerIntervalFromScaled (27143671602043587/50000000000000000:ℚ) (4091418082494,4096753871681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (57037467/40309760:ℚ) (21165086078147,21238680867888), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21575601593246,21652549424705)⟩,⟨powerIntervalFromScaled (15426451951791129/200000000000000000:ℚ) (235541568190,236832669664), powerIntervalFromScaled (160508339475756849/1000000000000000000:ℚ) (688133050961,690824075346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18007305844691,18056408603749), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909)⟩,⟨powerIntervalFromScaled (166566956803843151/1000000000000000000:ℚ) (726462698099,729245967173), powerIntervalFromScaled (47729152717328871/200000000000000000:ℚ) (1229353415077,1233117030153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946)⟩,⟨powerIntervalFromScaled (92906754270831129/200000000000000000:ℚ) (3257306542174,3262639126951), powerIntervalFromScaled (555140258899856849/1000000000000000000:ℚ) (4227373797651,4232685108993)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21575601593246,21652549424705), powerIntervalFromScaled (49131498887/34263296000:ℚ) (21782448259126,21861099446537)⟩,⟨powerIntervalFromScaled (101122662620740689/1000000000000000000:ℚ) (350050101233,351765573143), powerIntervalFromScaled (147630619715657179/1000000000000000000:ℚ) (608885885822,611376081547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18492954137141,18545665948889)⟩,⟨powerIntervalFromScaled (183912730049142821/1000000000000000000:ℚ) (839758265472,842797455488), powerIntervalFromScaled (223407486411859311/1000000000000000000:ℚ) (1116230988705,1119805910913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25714393591767,25827076644018)⟩,⟨powerIntervalFromScaled (492384871027140689/1000000000000000000:ℚ) (3546934534170,3552299963876), powerIntervalFromScaled (544228339463757179/1000000000000000000:ℚ) (4106365595766,4111699012162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (49131498887/34263296000:ℚ) (21782448259126,21861099446537), powerIntervalFromScaled (74022074299/51394944000:ℚ) (21990355196965,22070727710842)⟩,⟨powerIntervalFromScaled (104576185102688091/1000000000000000000:ℚ) (367677027738,369452412508), powerIntervalFromScaled (75734718978785337/500000000000000000:ℚ) (632187426130,634738155655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18492954137141,18545665948889), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18656380115340,18710319868723)⟩,⟨powerIntervalFromScaled (92285673127164663/500000000000000000:ℚ) (844161460033,847210124407), powerIntervalFromScaled (224373227095811909/1000000000000000000:ℚ) (1123297161164,1126884343651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25714393591767,25827076644018), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451)⟩,⟨powerIntervalFromScaled (497770718366788091/1000000000000000000:ℚ) (3603837113509,3609204849561), powerIntervalFromScaled (275017187759235337/500000000000000000:ℚ) (4170613455854,4175935773691)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (74022074299/51394944000:ℚ) (21990355196965,22070727710842), powerIntervalFromScaled (29738760107/20557977600:ℚ) (22199323153099,22281435024061)⟩,⟨powerIntervalFromScaled (107965507677930963/1000000000000000000:ℚ) (385240382127,387074233309), powerIntervalFromScaled (38811015268369357/250000000000000000:ℚ) (655367499189,657977200685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18656380115340,18710319868723), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18820578540782,18875758764792)⟩,⟨powerIntervalFromScaled (46330891213355643/250000000000000000:ℚ) (849199340536,852258803761), powerIntervalFromScaled (225432000484569037/1000000000000000000:ℚ) (1131060234770,1134660811864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26169954277367,26286770702969)⟩,⟨powerIntervalFromScaled (503093677167030963/1000000000000000000:ℚ) (3660356040825,3665724770515), powerIntervalFromScaled (138944407241069357/250000000000000000:ℚ) (4234476249600,4239786105164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (29738760107/20557977600:ℚ) (22199323153099,22281435024061), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22409352871122,22493222189704)⟩,⟨powerIntervalFromScaled (55645237489392527/500000000000000000:ℚ) (402720154154,404611029813), powerIntervalFromScaled (1986929002930867/12500000000000000:ℚ) (678408077581,681075207986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18820578540782,18875758764792), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649)⟩,⟨powerIntervalFromScaled (2327119760887883/12500000000000000:ℚ) (854876737164,857948317728), powerIntervalFromScaled (113291993126457473/500000000000000000:ℚ) (1139525948310,1143141043660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26169954277367,26286770702969), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748)⟩,⟨powerIntervalFromScaled (254176793702792527/500000000000000000:ℚ) (3716478149179,3721846606123), powerIntervalFromScaled (7018224075485867/12500000000000000:ℚ) (4297940245376,4303236325220)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22409352871122,22493222189704), powerIntervalFromScaled (149993104409/102789888000:ℚ) (22620445091900,22706090008373)⟩,⟨powerIntervalFromScaled (57275466490518709/500000000000000000:ℚ) (420097259721,422043724251), powerIntervalFromScaled (40650012016822973/250000000000000000:ℚ) (701291794493,704014830196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19151294737893,19208993650029)⟩,⟨powerIntervalFromScaled (46777396941777027/250000000000000000:ℚ) (861198904653,864283913869), powerIntervalFromScaled (113914681314731291/500000000000000000:ℚ) (1148700410566,1152331135924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26629814091900,26750840472433)⟩,⟨powerIntervalFromScaled (256775145219568709/500000000000000000:ℚ) (3772190505922,3777557469625), powerIntervalFromScaled (141768773618322973/250000000000000000:ℚ) (4360991938916,4366272979420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (149993104409/102789888000:ℚ) (22620445091900,22706090008373), powerIntervalFromScaled (75321378173/51394944000:ℚ) (22832600553599,22920039277782)⟩,⟨powerIntervalFromScaled (11774672898098831/100000000000000000:ℚ) (437353472034,439354097700), powerIntervalFromScaled (83090539314921617/500000000000000000:ℚ) (724001905799,726779343208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19151294737893,19208993650029), powerIntervalFromScaled (371798021/274106368:ℚ) (19317813507567,19376790716862)⟩,⟨powerIntervalFromScaled (94071888731078383/500000000000000000:ℚ) (868171520130,871271260954), powerIntervalFromScaled (22916830641971169/100000000000000000:ℚ) (1158590097741,1162237551738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26629814091900,26750840472433), powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160)⟩,⟨powerIntervalFromScaled (51868362898098831/100000000000000000:ℚ) (3827480407451,3832844702858), powerIntervalFromScaled (286314481733821617/500000000000000000:ℚ) (4423618048425,4428882835354)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (75321378173/51394944000:ℚ) (22832600553599,22920039277782), powerIntervalFromScaled (50430802761/34263296000:ℚ) (23045819991704,23135070792786)⟩,⟨powerIntervalFromScaled (60438855786946541/500000000000000000:ℚ) (454471360981,456524729217), powerIntervalFromScaled (33939449477604949/200000000000000000:ℚ) (746522255853,749352611841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19317813507567,19376790716862), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19485106720518,19545374915290)⟩,⟨powerIntervalFromScaled (37854468072315051/200000000000000000:ℚ) (875800680417,878916446247), powerIntervalFromScaled (115300496514653459/500000000000000000:ℚ) (1169201850520,1172867117422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27093978586292,27219291955570)⟩,⟨powerIntervalFromScaled (261876723539296541/500000000000000000:ℚ) (3882335374205,3887695871251), powerIntervalFromScaled (115623872733284949/200000000000000000:ℚ) (4485805509925,4491052877970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (50430802761/34263296000:ℚ) (23045819991704,23135070792786), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23260104139039,23351185345398)⟩,⟨powerIntervalFromScaled (123943730632406231/1000000000000000000:ℚ) (471434239494,473538942013), powerIntervalFromScaled (6925935647651141/40000000000000000:ℚ) (768837246491,771719058760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19485106720518,19545374915290), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678)⟩,⟨powerIntervalFromScaled (7619818615228859/40000000000000000:ℚ) (884092898788,887225972252), powerIntervalFromScaled (232127596486193769/1000000000000000000:ℚ) (1180542870769,1184227019231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27093978586292,27219291955570), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830)⟩,⟨powerIntervalFromScaled (528759590091206231/1000000000000000000:ℚ) (3936743145916,3942098759063), powerIntervalFromScaled (23341845085379141/40000000000000000:ℚ) (4547541472807,4552770305133)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23260104139039,23351185345398), powerIntervalFromScaled (152591712157/102789888000:ℚ) (23475453725792,23568383724813)⟩,⟨powerIntervalFromScaled (25388927457070197/200000000000000000:ℚ) (488226115917,490380755623), powerIntervalFromScaled (88267174125483809/500000000000000000:ℚ) (790931808925,793863636269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19822018453858,19884906842625)⟩,⟨powerIntervalFromScaled (95906669983916191/500000000000000000:ℚ) (893055101231,896206752956), powerIntervalFromScaled (46749657892469803/200000000000000000:ℚ) (1192620717900,1196324799701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27562453274140,27692131115649)⟩,⟨powerIntervalFromScaled (106740380933850197/200000000000000000:ℚ) (3990691677089,3996041364864), powerIntervalFromScaled (294454543667283809/500000000000000000:ℚ) (4608813295615,4614022523391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (152591712157/102789888000:ℚ) (23475453725792,23568383724813), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23691869479530,23786666717431)⟩,⟨powerIntervalFromScaled (4058758871805571/31250000000000000:ℚ) (504831651522,507034843286), powerIntervalFromScaled (44963739529353939/250000000000000000:ℚ) (812791378153,815771800653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19822018453858,19884906842625), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981)⟩,⟨powerIntervalFromScaled (48306537531896061/250000000000000000:ℚ) (902694622215,905866109581), powerIntervalFromScaled (7358226352988179/31250000000000000:ℚ) (1205443304921,1209168353689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27562453274140,27692131115649), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299)⟩,⟨powerIntervalFromScaled (16830632460393071/31250000000000000:ℚ) (4044169132699,4049511897219), powerIntervalFromScaled (148552019776053939/250000000000000000:ℚ) (4669608542005,4674797143937)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23691869479530,23786666717431), powerIntervalFromScaled (153891016031/102789888000:ℚ) (23909352125226,24006035106877)⟩,⟨powerIntervalFromScaled (132750524050927841/1000000000000000000:ℚ) (521236122507,523486493794), powerIntervalFromScaled (183110061658902483/1000000000000000000:ℚ) (834401869628,837429488775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981), powerIntervalFromScaled (1115394063/806195200:ℚ) (20162033876658,20227593685856)⟩,⟨powerIntervalFromScaled (194734080443197517/1000000000000000000:ℚ) (913019200011,916211765888), powerIntervalFromScaled (237272628009472159/1000000000000000000:ℚ) (1219018894179,1222765924105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299), powerIntervalFromScaled (649651937/403097600:ℚ) (28035243632258,28169363876629)⟩,⟨powerIntervalFromScaled (543394441451527841/1000000000000000000:ℚ) (4097163884101,4102498770596), powerIntervalFromScaled (599442938634102483/1000000000000000000:ℚ) (4729914976909,4735081978762)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (153891016031/102789888000:ℚ) (23909352125226,24006035106877), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (67777606261187231/500000000000000000:ℚ) (537425385869,539721577252), powerIntervalFromScaled (186299501040156127/1000000000000000000:ℚ) (855749657938,858823096691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20162033876658,20227593685856), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (196337314099043873/1000000000000000000:ℚ) (924036971589,927251843061), powerIntervalFromScaled (119588306167212769/500000000000000000:ℚ) (1233356092841,1237126097383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28035243632258,28169363876629), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (274072181612787231/500000000000000000:ℚ) (4149664505120,4154990601451), powerIntervalFromScaled (604613503446256127/1000000000000000000:ℚ) (4789720562860,4794865036980)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T17Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T17Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (173606784454835673/200000000000000000:ℚ) (8129830010044,8132285087100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2272082157360,2287651258613)⟩,⟨powerIntervalFromScaled (646597168579888151/1000000000000000000:ℚ) (5284017664611,5288935465619), powerIntervalFromScaled (94147418660046823/125000000000000000:ℚ) (6605518669421,6609514473036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1300659289351,1312942608799)⟩,⟨powerIntervalFromScaled (744068033561288151/1000000000000000000:ℚ) (6488944467959,6493038351360), powerIntervalFromScaled (104926409048309323/125000000000000000:ℚ) (7740659141298,7743550612276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066)⟩,⟨powerIntervalFromScaled (692798044534588151/1000000000000000000:ℚ) (5845389257132,5849968101394), powerIntervalFromScaled (99982782215246823/125000000000000000:ℚ) (7212981801438,7216419154603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2272082157360,2287651258613), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2717122258963,2733486743577)⟩,⟨powerIntervalFromScaled (665236621182309201/1000000000000000000:ℚ) (5508339029063,5513131323596), powerIntervalFromScaled (153251099240311719/200000000000000000:ℚ) (6773963670277,6777812470863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1300659289351,1312942608799), powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713)⟩,⟨powerIntervalFromScaled (773737963668709201/1000000000000000000:ℚ) (6870953522984,6874714901228), powerIntervalFromScaled (172679556600491719/200000000000000000:ℚ) (8066385099091,8068913206260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066), powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257)⟩,⟨powerIntervalFromScaled (709365607714309201/1000000000000000000:ℚ) (6051019069375,6055453669455), powerIntervalFromScaled (162466243704291719/200000000000000000:ℚ) (7378072740747,7381345166096)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2717122258963,2733486743577), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2955801548011,2972449990993)⟩,⟨powerIntervalFromScaled (694895704519482913/1000000000000000000:ℚ) (5871299967917,5875861209403), powerIntervalFromScaled (744846471953579593/1000000000000000000:ℚ) (6498878467408,6502964111007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1817347929535,1831685081651)⟩,⟨powerIntervalFromScaled (808972195453682913/1000000000000000000:ℚ) (7333482491631,7336799998743), powerIntervalFromScaled (853081456087779593/1000000000000000000:ℚ) (7925773547876,7928460910989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756)⟩,⟨powerIntervalFromScaled (737445478743182913/1000000000000000000:ℚ) (6404625909483,6408788835586), powerIntervalFromScaled (788896921552479593/1000000000000000000:ℚ) (7068779853465,7072356765851)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2955801548011,2972449990993), powerIntervalFromScaled (894817157/1511616000:ℚ) (3205349752860,3222200022972)⟩,⟨powerIntervalFromScaled (346572815840940517/500000000000000000:ℚ) (5849680215047,5854256155736), powerIntervalFromScaled (92717740907964613/125000000000000000:ℚ) (6459288662188,6463407011784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1817347929535,1831685081651), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2010385894024,2025303541951)⟩,⟨powerIntervalFromScaled (406417639891990517/500000000000000000:ℚ) (7384771414280,7388037033139), powerIntervalFromScaled (106948411138914613/125000000000000000:ℚ) (7959856065013,7962505157657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659)⟩,⟨powerIntervalFromScaled (366873912056590517/500000000000000000:ℚ) (6357699351222,6361900003010), powerIntervalFromScaled (98029307959127113/125000000000000000:ℚ) (7007745090613,7011379786776)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3205349752860,3222200022972), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3465836120250,3482801508487)⟩,⟨powerIntervalFromScaled (343992339624471109/500000000000000000:ℚ) (5786070910132,5790689421646), powerIntervalFromScaled (73525641016996269/100000000000000000:ℚ) (6376831473512,6381016805135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2010385894024,2025303541951), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2213969405417,2229406471433)⟩,⟨powerIntervalFromScaled (406662091477171109/500000000000000000:ℚ) (7391270483362,7394529490086), powerIntervalFromScaled (85475279605356269/100000000000000000:ℚ) (7948500758294,7951162625208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432)⟩,⟨powerIntervalFromScaled (363133286577221109/500000000000000000:ℚ) (6263090316518,6267365488969), powerIntervalFromScaled (77582090225996269/100000000000000000:ℚ) (6898030696157,6901767310841)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3465836120250,3482801508487), powerIntervalFromScaled (12838749773/20557977600:ℚ) (3600202182888,3617191215194)⟩,⟨powerIntervalFromScaled (138630882530387291/200000000000000000:ℚ) (5849788628889,5854364496158), powerIntervalFromScaled (358797372681848639/500000000000000000:ℚ) (6153988500869,6158347021900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2213969405417,2229406471433), powerIntervalFromScaled (17474506987/34263296000:ℚ) (2319740859223,2335413111803)⟩,⟨powerIntervalFromScaled (164266444598207291/200000000000000000:ℚ) (7497979705102,7501128960994), powerIntervalFromScaled (421390708423498639/500000000000000000:ℚ) (7786167182240,7789009067817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3230518932593,3247384463884)⟩,⟨powerIntervalFromScaled (146027017556587291/200000000000000000:ℚ) (6311956097193,6316193037615), powerIntervalFromScaled (377928207395698639/500000000000000000:ℚ) (6639894864106,6643861170565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (563201257538,570717154096), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (12838749773/20557977600:ℚ) (3600202182888,3617191215194), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3737327820031,3754317153908)⟩,⟨powerIntervalFromScaled (42993692616184261/62500000000000000:ℚ) (5785017769593,5789636977381), powerIntervalFromScaled (711987176275430903/1000000000000000000:ℚ) (6083762491618,6088173174025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/34263296000:ℚ) (2319740859223,2335413111803), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203)⟩,⟨powerIntervalFromScaled (51182745295590511/62500000000000000:ℚ) (7465837625555,7469020173982), powerIntervalFromScaled (840033308641930903/1000000000000000000:ℚ) (7749052323631,7751934678671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3230518932593,3247384463884), powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862)⟩,⟨powerIntervalFromScaled (45217738910221761/62500000000000000:ℚ) (6228013949591,6232316223115), powerIntervalFromScaled (748955501304930903/1000000000000000000:ℚ) (6551395226498,6555436942951)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3737327820031,3754317153908), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4019890077760,4036807828959)⟩,⟨powerIntervalFromScaled (133509862292548469/200000000000000000:ℚ) (5536376862941,5541152523026), powerIntervalFromScaled (712282082247570461/1000000000000000000:ℚ) (6087449368315,6091857341505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203), powerIntervalFromScaled (371798021/685265920:ℚ) (2653090287747,2669362471138)⟩,⟨powerIntervalFromScaled (160858769448968469/200000000000000000:ℚ) (7271521242247,7274900737300), powerIntervalFromScaled (843197016437270461/1000000000000000000:ℚ) (7791784988831,7794620726353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862), powerIntervalFromScaled (649651937/1027898880:ℚ) (3694748217400,3711739980151)⟩,⟨powerIntervalFromScaled (140011219268708469/200000000000000000:ℚ) (5935196248919,5939713371009), powerIntervalFromScaled (747861724681670461/1000000000000000000:ℚ) (6537402805154,6541456285584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4019890077760,4036807828959), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4313586294642,4330332680618)⟩,⟨powerIntervalFromScaled (652343369057563691/1000000000000000000:ℚ) (5352856836888,5357737572254), powerIntervalFromScaled (8698430984787463/12500000000000000:ℚ) (5883402383337,5887955345751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2653090287747,2669362471138), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623)⟩,⟨powerIntervalFromScaled (794840897857063691/1000000000000000000:ℚ) (7146832992792,7150334891601), powerIntervalFromScaled (10406930722303713/12500000000000000:ℚ) (7648330657783,7651321529614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3694748217400,3711739980151), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822)⟩,⟨powerIntervalFromScaled (681387620737163691/1000000000000000000:ℚ) (5705082676488,5709753913432), powerIntervalFromScaled (9104858310237463/12500000000000000:ℚ) (6289880986867,6294135267126)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4313586294642,4330332680618), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4934625732389,4950713498778)⟩,⟨powerIntervalFromScaled (120457729094026097/200000000000000000:ℚ) (4762800560576,4767955310535), powerIntervalFromScaled (170989525364602149/250000000000000000:ℚ) (5736596000187,5741246918985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277)⟩,⟨powerIntervalFromScaled (151277636384046097/200000000000000000:ℚ) (6646730004366,6650690414853), powerIntervalFromScaled (206609698129827149/250000000000000000:ℚ) (7566278317750,7569356165075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270)⟩,⟨powerIntervalFromScaled (124647955824186097/200000000000000000:ℚ) (5007121290844,5012174801272), powerIntervalFromScaled (178254839964102149/250000000000000000:ℚ) (6096669810430,6101070993945)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4934625732389,4950713498778), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (317113713380662769/500000000000000000:ℚ) (5136789709479,5141782374076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (394206218887112769/500000000000000000:ℚ) (7062429834583,7066012794657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (327602537007462769/500000000000000000:ℚ) (5387244922947,5392106658121)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9626344171592,9628033657549)⟩,⟨powerIntervalFromScaled (1648866342451/10000000000000:ℚ) (715766405525,718524237012), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807)⟩,⟨powerIntervalFromScaled (3909627854193/10000000000000:ℚ) (2531099545257,2536176024063), powerIntervalFromScaled (146167487576811531/200000000000000000:ℚ) (6320840830756,6325070760511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517)⟩,⟨powerIntervalFromScaled (1031587477483/10000000000000:ℚ) (360409230204,362160065459), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9626344171592,9628033657549), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (417383288399611849/1000000000000000000:ℚ) (2785202919420,2790399714085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (90635485769569097/1000000000000000000:ℚ) (298240063274,299771648061), powerIntervalFromScaled (644331873966611849/1000000000000000000:ℚ) (5256957158180,5261889172620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (355600869557511849/1000000000000000000:ℚ) (2203308086112,2208173713320)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15998617350289,16033460912579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45014268095375673/200000000000000000:ℚ) (1128413925633,1132009945489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610)⟩,⟨powerIntervalFromScaled (15651289644004327/200000000000000000:ℚ) (240580783670,241892039739), powerIntervalFromScaled (44399204521885791/100000000000000000:ℚ) (3048758063063,3054043905868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86431506392755673/200000000000000000:ℚ) (2930608921992,2935859136031)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15998617350289,16033460912579), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17229779376875,17273231915434)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3859128405525139/20000000000000000:ℚ) (900851742853,904019449729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14087296416572,14109663933624)⟩,⟨powerIntervalFromScaled (2468007558094861/20000000000000000:ℚ) (468413797812,470509425925), powerIntervalFromScaled (331236899277017887/1000000000000000000:ℚ) (1986006685642,1990693854637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393)⟩,⟨powerIntervalFromScaled (175802649915682113/1000000000000000000:ℚ) (786140457440,789061516170), powerIntervalFromScaled (8611482189443139/20000000000000000:ℚ) (2914913348889,2920158312927)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17229779376875,17273231915434), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17863773448710,17911821181231)⟩,⟨powerIntervalFromScaled (21352225818012461/500000000000000000:ℚ) (99182018124,99851544113), powerIntervalFromScaled (163375260528537637/1000000000000000000:ℚ) (706188576659,708923432264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14087296416572,14109663933624), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14656846547688,14682812307052)⟩,⟨powerIntervalFromScaled (159525626889362363/1000000000000000000:ℚ) (681978192789,684654118386), powerIntervalFromScaled (135771922197137539/500000000000000000:ℚ) (1485008138094,1489144079066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20380298255563,20447587045354)⟩,⟨powerIntervalFromScaled (139280287950662461/500000000000000000:ℚ) (1541480406611,1545689497688), powerIntervalFromScaled (416951846940837637/1000000000000000000:ℚ) (2780992037690,2786187123075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17863773448710,17911821181231), powerIntervalFromScaled (100510561/75580800:ℚ) (18510086959952,18562927188348)⟩,⟨powerIntervalFromScaled (10579480637132221/200000000000000000:ℚ) (135653729345,136507103656), powerIntervalFromScaled (1422728671181021/8000000000000000:ℚ) (799511535004,802462539545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14656846547688,14682812307052), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886)⟩,⟨powerIntervalFromScaled (1212985877988579/8000000000000000:ℚ) (633126724331,635679867361), powerIntervalFromScaled (53559057383307779/200000000000000000:ℚ) (1455113527339,1459209482916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20380298255563,20447587045354), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702)⟩,⟨powerIntervalFromScaled (60909976774192221/200000000000000000:ℚ) (1756351430991,1760812116681), powerIntervalFromScaled (3582728516264221/8000000000000000:ℚ) (3087501709445,3092797768562)⟩⟩])))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18510086959952,18562927188348), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19168752387535,19226584999041)⟩,⟨powerIntervalFromScaled (15421790921226307/250000000000000000:ℚ) (169863396326,170875928040), powerIntervalFromScaled (38183760578359511/200000000000000000:ℚ) (886968685070,890107734317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15832402415806,15866116825833)⟩,⟨powerIntervalFromScaled (29025602885800489/200000000000000000:ℚ) (593845035445,596295467941), powerIntervalFromScaled (66366961489873693/250000000000000000:ℚ) (1436649349353,1440720161365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226)⟩,⟨powerIntervalFromScaled (82398036412626307/250000000000000000:ℚ) (1971596278170,1976270425305), powerIntervalFromScaled (95561686742059511/200000000000000000:ℚ) (3394378009427,3399730625698)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19168752387535,19226584999041), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19502727097713,19563131658295)⟩,⟨powerIntervalFromScaled (1972786305357443/20000000000000000:ℚ) (337545621465,339217807458), powerIntervalFromScaled (8431146165286549/50000000000000000:ℚ) (739618284696,742432524618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15832402415806,15866116825833), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16133911716132,16169680323520)⟩,⟨powerIntervalFromScaled (8536110508588451/50000000000000000:ℚ) (753127905180,755973593478), powerIntervalFromScaled (4699913638100557/20000000000000000:ℚ) (1201943080439,1205662425643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22434152648992,22518230090834)⟩,⟨powerIntervalFromScaled (7665091392371443/20000000000000000:ℚ) (2458427511624,2463462891040), powerIntervalFromScaled (23206638327981549/50000000000000000:ℚ) (3253193743688,3258525599152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19502727097713,19563131658295), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19839801766158,19902829203770)⟩,⟨powerIntervalFromScaled (102457180033501519/1000000000000000000:ℚ) (356829026829,358567690124), powerIntervalFromScaled (86806577074893731/500000000000000000:ℚ) (771858244397,774746949430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16133911716132,16169680323520), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271)⟩,⟨powerIntervalFromScaled (84517481600056269/500000000000000000:ℚ) (742263792827,745084219292), powerIntervalFromScaled (234424358124598481/1000000000000000000:ℚ) (1197670452612,1201382815449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22434152648992,22518230090834), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966)⟩,⟨powerIntervalFromScaled (395599735161401519/1000000000000000000:ℚ) (2575137557911,2580237455046), powerIntervalFromScaled (238930209884693731/500000000000000000:ℚ) (3394918312651,3400270991689)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19839801766158,19902829203770), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20179980330237,20245681887816)⟩,⟨powerIntervalFromScaled (105917755473043977/1000000000000000000:ℚ) (374597971479,376396538672), powerIntervalFromScaled (2785099559611223/15625000000000000:ℚ) (802178507736,805135445946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16746104708069,16786124518493)⟩,⟨powerIntervalFromScaled (5240917659911929/31250000000000000:ℚ) (733763444496,736563943573), powerIntervalFromScaled (234214647701556023/1000000000000000000:ℚ) (1196103347992,1199813144276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23285405046637,23376702982247)⟩,⟨powerIntervalFromScaled (407702651205643977/1000000000000000000:ℚ) (2691206507604,2696362910460), powerIntervalFromScaled (15354640039319321/31250000000000000:ℚ) (3536017788618,3541382624296)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20179980330237,20245681887816), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20523266701269,20591693934983)⟩,⟨powerIntervalFromScaled (54509699212396059/500000000000000000:ℚ) (390754222718,392606184624), powerIntervalFromScaled (1140754843189493/6250000000000000:ℚ) (830476331241,833495438561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16746104708069,16786124518493), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989)⟩,⟨powerIntervalFromScaled (1042169911181757/6250000000000000:ℚ) (727612945285,730398936070), powerIntervalFromScaled (117184081896003941/500000000000000000:ℚ) (1197250465128,1200962140417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23285405046637,23376702982247), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904)⟩,⟨powerIntervalFromScaled (209780935032396059/500000000000000000:ℚ) (2806496705650,2811702001936), powerIntervalFromScaled (1576860498132559/3125000000000000:ℚ) (3676351092879,3681719871859)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20523266701269,20591693934983), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20869664764901,20940869542423)⟩,⟨powerIntervalFromScaled (5588024757860249/50000000000000000:ℚ) (405210841733,407109751295), powerIntervalFromScaled (93217297262663263/500000000000000000:ℚ) (856657636644,859733006834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17370558318789,17415021966472)⟩,⟨powerIntervalFromScaled (83075081534886737/500000000000000000:ℚ) (723804867848,726581837782), powerIntervalFromScaled (11744324528764751/50000000000000000:ℚ) (1201126124212,1204844136057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470)⟩,⟨powerIntervalFromScaled (21558798591795249/50000000000000000:ℚ) (2920876127994,2926123101004), powerIntervalFromScaled (258799746665013263/500000000000000000:ℚ) (3815782258776,3821147216451)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20869664764901,20940869542423), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21219178381468,21293212880272)⟩,⟨powerIntervalFromScaled (11413946032223411/100000000000000000:ℚ) (417891470366,419830937833), powerIntervalFromScaled (94993046531383191/500000000000000000:ℚ) (880636587058,883762460335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17370558318789,17415021966472), powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058)⟩,⟨powerIntervalFromScaled (82960001979316809/500000000000000000:ℚ) (722338500055,725111988548), powerIntervalFromScaled (23577118428896589/100000000000000000:ℚ) (1207750349201,1211479149143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470), powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475)⟩,⟨powerIntervalFromScaled (44254356338153411/100000000000000000:ℚ) (3034218014098,3039499837981), powerIntervalFromScaled (265179675891533191/500000000000000000:ℚ) (3954180128473,3959533943651)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21219178381468,21293212880272), powerIntervalFromScaled (17197083823/12092928000:ℚ) (21395104721626,21470573743976)⟩,⟨powerIntervalFromScaled (5308292197243913/40000000000000000:ℚ) (520987880783,523237543811), powerIntervalFromScaled (8767906416308587/50000000000000000:ℚ) (783234116665,786148622582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058), powerIntervalFromScaled (89603323061/68526592000:ℚ) (17846964605457,17894889136530)⟩,⟨powerIntervalFromScaled (9110516620921413/50000000000000000:ℚ) (828410673463,831425290893), powerIntervalFromScaled (8818848209744087/40000000000000000:ℚ) (1094833594935,1098370990971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24816147213676,24920791442006)⟩,⟨powerIntervalFromScaled (18808633853415913/40000000000000000:ℚ) (3315759554312,3321101690115), powerIntervalFromScaled (26018994906458587/50000000000000000:ℚ) (3845806377995,3851169531160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (17197083823/12092928000:ℚ) (21395104721626,21470573743976), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21571811386359,21648728092036)⟩,⟨powerIntervalFromScaled (16718421247502939/125000000000000000:ℚ) (526972171762,529238860613), powerIntervalFromScaled (176735427306903023/1000000000000000000:ℚ) (792250139920,795184922774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89603323061/68526592000:ℚ) (17846964605457,17894889136530), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18007305844691,18056408603749)⟩,⟨powerIntervalFromScaled (182496521521796977/1000000000000000000:ℚ) (830314892652,833333649342), powerIntervalFromScaled (27633330204609561/125000000000000000:ℚ) (1099162083145,1102707119276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24816147213676,24920791442006), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123)⟩,⟨powerIntervalFromScaled (59481452398127939/125000000000000000:ℚ) (3374060186253,3379410350989), powerIntervalFromScaled (526435296215603023/1000000000000000000:ℚ) (3911452454128,3916810474797)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21571811386359,21648728092036), powerIntervalFromScaled (294581213117/205579776000:ℚ) (21749298851248,21827676438291)⟩,⟨powerIntervalFromScaled (16837022135511727/125000000000000000:ℚ) (532450213965,534732401159), powerIntervalFromScaled (178021040834356849/1000000000000000000:ℚ) (800695383856,803649023910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18007305844691,18056408603749), powerIntervalFromScaled (90346919103/68526592000:ℚ) (18168417507682,18218710862557)⟩,⟨powerIntervalFromScaled (182875516739043151/1000000000000000000:ℚ) (832838745008,835862978041), powerIntervalFromScaled (27719297135338273/125000000000000000:ℚ) (1104168254713,1107722096052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25263126446292,25371752251941)⟩,⟨powerIntervalFromScaled (60178144732261727/125000000000000000:ℚ) (3432032292195,3437388983629), powerIntervalFromScaled (532428622199356849/1000000000000000000:ℚ) (3976770771044,3982122090188)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (294581213117/205579776000:ℚ) (21749298851248,21827676438291), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21927567590361,22007419294960)⟩,⟨powerIntervalFromScaled (27110707413811129/200000000000000000:ℚ) (537415668104,539711832199), powerIntervalFromScaled (179214763683239701/1000000000000000000:ℚ) (808562319757,811533408567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90346919103/68526592000:ℚ) (18168417507682,18218710862557), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909)⟩,⟨powerIntervalFromScaled (183347519621860299/1000000000000000000:ℚ) (835985352785,839016397785), powerIntervalFromScaled (44506919457508871/200000000000000000:ℚ) (1109856350777,1113420156509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25263126446292,25371752251941), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946)⟩,⟨powerIntervalFromScaled (97387259314691129/200000000000000000:ℚ) (3489661709585,3495023473477), powerIntervalFromScaled (538359696081839701/1000000000000000000:ℚ) (4041746633479,4047089734018)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21927567590361,22007419294960), powerIntervalFromScaled (296812001243/205579776000:ℚ) (22106618076258,22187957172656)⟩,⟨powerIntervalFromScaled (136319262332240689/1000000000000000000:ℚ) (541862725366,544171350194), powerIntervalFromScaled (180316392327557179/1000000000000000000:ℚ) (815843891146,818831030663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18492954137141,18545665948889)⟩,⟨powerIntervalFromScaled (183912730049142821/1000000000000000000:ℚ) (839758265472,842797455488), powerIntervalFromScaled (223407486411859311/1000000000000000000:ℚ) (1116230988705,1119805910913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25714393591767,25827076644018)⟩,⟨powerIntervalFromScaled (492384871027140689/1000000000000000000:ℚ) (3546934534170,3552299963876), powerIntervalFromScaled (544228339463757179/1000000000000000000:ℚ) (4106365595766,4111699012162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (296812001243/205579776000:ℚ) (22106618076258,22187957172656), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22286450780006,22369290580395)⟩,⟨powerIntervalFromScaled (136993166815888091/1000000000000000000:ℚ) (545786101876,548105675743), powerIntervalFromScaled (90662862456435337/500000000000000000:ℚ) (822533508630,825535310279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18492954137141,18545665948889), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18656380115340,18710319868723)⟩,⟨powerIntervalFromScaled (92285673127164663/500000000000000000:ℚ) (844161460033,847210124407), powerIntervalFromScaled (224373227095811909/1000000000000000000:ℚ) (1123297161164,1126884343651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25714393591767,25827076644018), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451)⟩,⟨powerIntervalFromScaled (497770718366788091/1000000000000000000:ℚ) (3603837113509,3609204849561), powerIntervalFromScaled (275017187759235337/500000000000000000:ℚ) (4170613455854,4175935773691)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22286450780006,22369290580395), powerIntervalFromScaled (299042789369/205579776000:ℚ) (22467066171187,22551420025607)⟩,⟨powerIntervalFromScaled (137575065982030963/1000000000000000000:ℚ) (549181034198,551510049070), powerIntervalFromScaled (45560640307019357/250000000000000000:ℚ) (828625045465,831640129201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18656380115340,18710319868723), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18820578540782,18875758764792)⟩,⟨powerIntervalFromScaled (46330891213355643/250000000000000000:ℚ) (849199340536,852258803761), powerIntervalFromScaled (225432000484569037/1000000000000000000:ℚ) (1131060234770,1134660811864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26169954277367,26286770702969)⟩,⟨powerIntervalFromScaled (503093677167030963/1000000000000000000:ℚ) (3660356040825,3665724770515), powerIntervalFromScaled (138944407241069357/250000000000000000:ℚ) (4234476249600,4239786105164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (299042789369/205579776000:ℚ) (22467066171187,22551420025607), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22648464717907,22734346014149)⟩,⟨powerIntervalFromScaled (69032388393792527/500000000000000000:ℚ) (552043275827,554380226485), powerIntervalFromScaled (2288333783487117/12500000000000000:ℚ) (834112833826,837139827172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18820578540782,18875758764792), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649)⟩,⟨powerIntervalFromScaled (2327119760887883/12500000000000000:ℚ) (854876737164,857948317728), powerIntervalFromScaled (113291993126457473/500000000000000000:ℚ) (1139525948310,1143141043660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26169954277367,26286770702969), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748)⟩,⟨powerIntervalFromScaled (254176793702792527/500000000000000000:ℚ) (3716478149179,3721846606123), powerIntervalFromScaled (7018224075485867/12500000000000000:ℚ) (4297940245376,4303236325220)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22648464717907,22734346014149), powerIntervalFromScaled (60254715499/41115955200:ℚ) (22830646886809,22918069050315)⟩,⟨powerIntervalFromScaled (69231058829768709/500000000000000000:ℚ) (554369094633,556712477816), powerIntervalFromScaled (45949488065372973/250000000000000000:ℚ) (838991661748,842029198818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19151294737893,19208993650029)⟩,⟨powerIntervalFromScaled (46777396941777027/250000000000000000:ℚ) (861198904653,864283913869), powerIntervalFromScaled (113914681314731291/500000000000000000:ℚ) (1148700410566,1152331135924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26629814091900,26750840472433)⟩,⟨powerIntervalFromScaled (256775145219568709/500000000000000000:ℚ) (3772190505922,3777557469625), powerIntervalFromScaled (141768773618322973/250000000000000000:ℚ) (4360991938916,4366272979420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (60254715499/41115955200:ℚ) (22830646886809,22918069050315), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23013613143081,23102589636843)⟩,⟨powerIntervalFromScaled (13876690847188831/100000000000000000:ℚ) (556155271234,558503584761), powerIntervalFromScaled (92218057267971617/500000000000000000:ℚ) (843256770708,846303491207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19151294737893,19208993650029), powerIntervalFromScaled (371798021/274106368:ℚ) (19317813507567,19376790716862)⟩,⟨powerIntervalFromScaled (94071888731078383/500000000000000000:ℚ) (868171520130,871271260954), powerIntervalFromScaled (22916830641971169/100000000000000000:ℚ) (1158590097741,1162237551738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26629814091900,26750840472433), powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160)⟩,⟨powerIntervalFromScaled (51868362898098831/100000000000000000:ℚ) (3827480407451,3832844702858), powerIntervalFromScaled (286314481733821617/500000000000000000:ℚ) (4423618048425,4428882835354)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23013613143081,23102589636843), powerIntervalFromScaled (303504365621/205579776000:ℚ) (23197363950468,23287908274932)⟩,⟨powerIntervalFromScaled (69489485261046541/500000000000000000:ℚ) (557399098273,559750840153), powerIntervalFromScaled (36996199120524949/200000000000000000:ℚ) (846903853842,849958402054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19317813507567,19376790716862), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19485106720518,19545374915290)⟩,⟨powerIntervalFromScaled (37854468072315051/200000000000000000:ℚ) (875800680417,878916446247), powerIntervalFromScaled (115300496514653459/500000000000000000:ℚ) (1169201850520,1172867117422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27093978586292,27219291955570)⟩,⟨powerIntervalFromScaled (261876723539296541/500000000000000000:ℚ) (3882335374205,3887695871251), powerIntervalFromScaled (115623872733284949/200000000000000000:ℚ) (4485805509925,4491052877970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (303504365621/205579776000:ℚ) (23197363950468,23287908274932), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23381899771279,23474025464247)⟩,⟨powerIntervalFromScaled (139098126508806231/1000000000000000000:ℚ) (558098380581,560452048105), powerIntervalFromScaled (7417296123047141/40000000000000000:ℚ) (849929054750,852990078512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19485106720518,19545374915290), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678)⟩,⟨powerIntervalFromScaled (7619818615228859/40000000000000000:ℚ) (884092898788,887225972252), powerIntervalFromScaled (232127596486193769/1000000000000000000:ℚ) (1180542870769,1184227019231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27093978586292,27219291955570), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830)⟩,⟨powerIntervalFromScaled (528759590091206231/1000000000000000000:ℚ) (3936743145916,3942098759063), powerIntervalFromScaled (23341845085379141/40000000000000000:ℚ) (4547541472807,4552770305133)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23381899771279,23474025464247), powerIntervalFromScaled (305735153747/205579776000:ℚ) (23567221066398,23660941702932)⟩,⟨powerIntervalFromScaled (27824840101870197/200000000000000000:ℚ) (558251436217,560605525046), powerIntervalFromScaled (92895073031433809/500000000000000000:ℚ) (852328966916,855395116579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19822018453858,19884906842625)⟩,⟨powerIntervalFromScaled (95906669983916191/500000000000000000:ℚ) (893055101231,896206752956), powerIntervalFromScaled (46749657892469803/200000000000000000:ℚ) (1192620717900,1196324799701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27562453274140,27692131115649)⟩,⟨powerIntervalFromScaled (106740380933850197/200000000000000000:ℚ) (3990691677089,3996041364864), powerIntervalFromScaled (294454543667283809/500000000000000000:ℚ) (4608813295615,4614022523391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (305735153747/205579776000:ℚ) (23567221066398,23660941702932), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23753328295294,23848657487618)⟩,⟨powerIntervalFromScaled (4345531811199321/31250000000000000:ℚ) (557857098393,560210101632), powerIntervalFromScaled (46513508784028939/250000000000000000:ℚ) (854100633698,857170561074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19822018453858,19884906842625), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981)⟩,⟨powerIntervalFromScaled (48306537531896061/250000000000000000:ℚ) (902694622215,905866109581), powerIntervalFromScaled (7358226352988179/31250000000000000:ℚ) (1205443304921,1209168353689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27562453274140,27692131115649), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299)⟩,⟨powerIntervalFromScaled (16830632460393071/31250000000000000:ℚ) (4044169132699,4049511897219), powerIntervalFromScaled (148552019776053939/250000000000000000:ℚ) (4669608542005,4674797143937)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23753328295294,23848657487618), powerIntervalFromScaled (307965941873/205579776000:ℚ) (23940221916030,24037173313436)⟩,⟨powerIntervalFromScaled (138896405627327841/1000000000000000000:ℚ) (556914718276,559265125545), powerIntervalFromScaled (186223882314802483/1000000000000000000:ℚ) (855241548905,858313906203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981), powerIntervalFromScaled (1115394063/806195200:ℚ) (20162033876658,20227593685856)⟩,⟨powerIntervalFromScaled (194734080443197517/1000000000000000000:ℚ) (913019200011,916211765888), powerIntervalFromScaled (237272628009472159/1000000000000000000:ℚ) (1219018894179,1222765924105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299), powerIntervalFromScaled (649651937/403097600:ℚ) (28035243632258,28169363876629)⟩,⟨powerIntervalFromScaled (543394441451527841/1000000000000000000:ℚ) (4097163884101,4102498770596), powerIntervalFromScaled (599442938634102483/1000000000000000000:ℚ) (4729914976909,4735081978762)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (307965941873/205579776000:ℚ) (23940221916030,24037173313436), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (69321095801387231/500000000000000000:ℚ) (555424168682,557770465179), powerIntervalFromScaled (186299501040156127/1000000000000000000:ℚ) (855749657938,858823096691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20162033876658,20227593685856), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (196337314099043873/1000000000000000000:ℚ) (924036971589,927251843061), powerIntervalFromScaled (119588306167212769/500000000000000000:ℚ) (1233356092841,1237126097383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28035243632258,28169363876629), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (274072181612787231/500000000000000000:ℚ) (4149664505120,4154990601451), powerIntervalFromScaled (604613503446256127/1000000000000000000:ℚ) (4789720562860,4794865036980)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T17Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T17Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T17Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T17Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T17Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T17Pack4Fast.wy smallRowParametersB6T17Pack4Fast.wz smallRowParametersB6T17Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T18Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7912246273129/8000000000000:ℚ),(6829822273129/8000000000000:ℚ),(-449627/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (177275061544955673/200000000000000000:ℚ) (8382364866131,8384522161590)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136), powerIntervalFromScaled (1776981197/6424368000:ℚ) (614921610757,622875475768)⟩,⟨powerIntervalFromScaled (813074746864388151/1000000000000000000:ℚ) (7387954462935,7391216844410), powerIntervalFromScaled (194111448033231719/200000000000000000:ℚ) (9572214644670,9572824974461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713)⟩,⟨powerIntervalFromScaled (710514962569888151/1000000000000000000:ℚ) (6065367640930,6069791791690), powerIntervalFromScaled (178546568925151719/200000000000000000:ℚ) (8470467861441,8472518643618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929), powerIntervalFromScaled (837540147/2141456000:ℚ) (1304017315039,1316316706435)⟩,⟨powerIntervalFromScaled (743730623797688151/1000000000000000000:ℚ) (6484640125727,6488737572507), powerIntervalFromScaled (185066253451471719/200000000000000000:ℚ) (8926765093462,8928243172864)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (614921610757,622875475768), powerIntervalFromScaled (1401204777/4282912000:ℚ) (885185994980,895131642503)⟩,⟨powerIntervalFromScaled (902627539368482913/1000000000000000000:ℚ) (8608167322965,8610048963389), powerIntervalFromScaled (121978740123639613/125000000000000000:ℚ) (9648387698135,9648891352696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2010385894024,2025303541951)⟩,⟨powerIntervalFromScaled (789610349423682913/1000000000000000000:ℚ) (7078133877640,7081701866220), powerIntervalFromScaled (109230605037839613/125000000000000000:ℚ) (8209573366940,8211935630834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1304017315039,1316316706435), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1697700392366,1711630735533)⟩,⟨powerIntervalFromScaled (820977630065482913/1000000000000000000:ℚ) (7493244428098,7496398601384), powerIntervalFromScaled (113365043820114613/125000000000000000:ℚ) (8668126365217,8669933349861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (885185994980,895131642503), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916)⟩,⟨powerIntervalFromScaled (457085288803021109/500000000000000000:ℚ) (8769691071675,8771370220703), powerIntervalFromScaled (983488795066230903/1000000000000000000:ℚ) (9759373157393,9759719818564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2010385894024,2025303541951), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203)⟩,⟨powerIntervalFromScaled (395928978788671109/500000000000000000:ℚ) (7107628700413,7111168432906), powerIntervalFromScaled (870968805161830903/1000000000000000000:ℚ) (8170074686413,8172483064465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1697700392366,1711630735533), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2147862302455,2163140591914)⟩,⟨powerIntervalFromScaled (409975385453121109/500000000000000000:ℚ) (7479536967690,7482705351037), powerIntervalFromScaled (902237355327630903/1000000000000000000:ℚ) (8602724032733,8604612420615)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1391622194753,1404327022829)⟩,⟨powerIntervalFromScaled (186159478415148469/200000000000000000:ℚ) (9004015819916,9005393529921), powerIntervalFromScaled (965103545643970461/1000000000000000000:ℚ) (9493627849489,9494347309555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203), powerIntervalFromScaled (371798021/685265920:ℚ) (2653090287747,2669362471138)⟩,⟨powerIntervalFromScaled (160858769448968469/200000000000000000:ℚ) (7271521242247,7274900737300), powerIntervalFromScaled (843197016437270461/1000000000000000000:ℚ) (7791784988831,7794620726353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2147862302455,2163140591914), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2394455147027,2410280042949)⟩,⟨powerIntervalFromScaled (166040418012748469/200000000000000000:ℚ) (7616736392390,7619760906726), powerIntervalFromScaled (871228634005170461/1000000000000000000:ℚ) (8173640627021,8176044853290)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1391622194753,1404327022829), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721)⟩,⟨powerIntervalFromScaled (925220890047263691/1000000000000000000:ℚ) (8925207343960,8926687437310), powerIntervalFromScaled (11983765838546213/12500000000000000:ℚ) (9401634171794,9402480175553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2653090287747,2669362471138), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623)⟩,⟨powerIntervalFromScaled (794840897857063691/1000000000000000000:ℚ) (7146832992792,7150334891601), powerIntervalFromScaled (10406930722303713/12500000000000000:ℚ) (7648330657783,7651321529614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2394455147027,2410280042949), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2655555088115,2671830955378)⟩,⟨powerIntervalFromScaled (818193541581563691/1000000000000000000:ℚ) (7456098289054,7459290885658), powerIntervalFromScaled (10730224648203713/12500000000000000:ℚ) (7998412573562,8001018115773)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734)⟩,⟨powerIntervalFromScaled (178710164894906097/200000000000000000:ℚ) (8481824607380,8483861562258), powerIntervalFromScaled (239128327460777149/250000000000000000:ℚ) (9370260697065,9371149558090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277)⟩,⟨powerIntervalFromScaled (151277636384046097/200000000000000000:ℚ) (6646730004366,6650690414853), powerIntervalFromScaled (206609698129827149/250000000000000000:ℚ) (7566278317750,7569356165075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2655555088115,2671830955378), powerIntervalFromScaled (762384863/1284873600:ℚ) (3221744339019,3238604652915)⟩,⟨powerIntervalFromScaled (154699906011286097/200000000000000000:ℚ) (6867856154092,6871620355152), powerIntervalFromScaled (212440305527777149/250000000000000000:ℚ) (7880685497415,7883423160668)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (462688058888362769/500000000000000000:ℚ) (8927398091770,8928875352684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (394206218887112769/500000000000000000:ℚ) (7062429834583,7066012794657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3221744339019,3238604652915), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (402757783049162769/500000000000000000:ℚ) (7287685946981,7291049344261)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (51477517/75580800:ℚ) (4345675068708,4362397034205)⟩,⟨powerIntervalFromScaled (1382900593159/2000000000000:ℚ) (5828760755611,5833350808528), powerIntervalFromScaled (833711317882272057/1000000000000000000:ℚ) (7663883430022,7666857670921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5853271076700,5867735559345)⟩,⟨powerIntervalFromScaled (1081832888131/2000000000000:ℚ) (4069858816363,4075197887579), powerIntervalFromScaled (687010790005672057/1000000000000000000:ℚ) (5774092325183,5778718739731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (5111228189/6424368000:ℚ) (6088465457728,6102403182462)⟩,⟨powerIntervalFromScaled (2587248408769/5000000000000:ℚ) (3814166638306,3819531683340), powerIntervalFromScaled (687010790005672057/1000000000000000000:ℚ) (5774092325183,5778718739731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4345675068708,4362397034205), powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913)⟩,⟨powerIntervalFromScaled (137945444696522851/250000000000000000:ℚ) (4190011398062,4195330080332), powerIntervalFromScaled (149916479754111531/200000000000000000:ℚ) (6559419241964,6563454192661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5853271076700,5867735559345), powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807)⟩,⟨powerIntervalFromScaled (100834013624172851/250000000000000000:ℚ) (2649143553037,2654280339186), powerIntervalFromScaled (119764559594271531/200000000000000000:ℚ) (4722758076202,4727927700356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5111228189/6424368000:ℚ) (6088465457728,6102403182462), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076)⟩,⟨powerIntervalFromScaled (87463461192447851/250000000000000000:ℚ) (2151409408417,2156235379255), powerIntervalFromScaled (115060671973711531/200000000000000000:ℚ) (4453875496381,4459131966218)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7640048923568,7649532023754)⟩,⟨powerIntervalFromScaled (418419403060369097/1000000000000000000:ℚ) (2795323660453,2800524525365), powerIntervalFromScaled (676400998594517087/1000000000000000000:ℚ) (5644105096656,5648814927143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9047206830287,9051382392452)⟩,⟨powerIntervalFromScaled (278234366190569097/1000000000000000000:ℚ) (1538840243214,1543045982606), powerIntervalFromScaled (527553464789017087/1000000000000000000:ℚ) (3923612831917,3928969724659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076), powerIntervalFromScaled (2136844021/2141456000:ℚ) (9953324341210,9953538935960)⟩,⟨powerIntervalFromScaled (188018711839769097/1000000000000000000:ℚ) (867327369175,870425330860), powerIntervalFromScaled (473890794221117087/1000000000000000000:ℚ) (3353739485819,3359087020186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7640048923568,7649532023754), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (59035324717648281/200000000000000000:ℚ) (1677836102914,1682209569852), powerIntervalFromScaled (616012813202011849/1000000000000000000:ℚ) (4922407807270,4927498432991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9047206830287,9051382392452), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (33835833679248281/200000000000000000:ℚ) (743190370255,746012960268), powerIntervalFromScaled (475297022530111849/1000000000000000000:ℚ) (3368308772077,3373658210492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2136844021/2141456000:ℚ) (9953324341210,9953538935960), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (6930018212168281/200000000000000000:ℚ) (73053595125,73579543674), powerIntervalFromScaled (384685271437811849/1000000000000000000:ℚ) (2471865287711,2476908500312)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779)⟩,⟨powerIntervalFromScaled (36642567480624327/200000000000000000:ℚ) (835087110782,838116212981), powerIntervalFromScaled (56969438278275791/100000000000000000:ℚ) (4390492145884,4395765692304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610)⟩,⟨powerIntervalFromScaled (15651289644004327/200000000000000000:ℚ) (240580783670,241892039739), powerIntervalFromScaled (44399204521885791/100000000000000000:ℚ) (3048758063063,3054043905868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (453519761/377904000:ℚ) (14828724917206,14855796993006)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31017412849375791/100000000000000000:ℚ) (1804005176048,1808516283807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779), powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452)⟩,⟨powerIntervalFromScaled (1690128992438861/20000000000000000:ℚ) (269202819515,270625709544), powerIntervalFromScaled (107879799413487779/200000000000000000:ℚ) (4053166609214,4058508107200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886)⟩,⟨powerIntervalFromScaled (150767421570861/20000000000000000:ℚ) (7843964495,7926188269), powerIntervalFromScaled (87006512634767779/200000000000000000:ℚ) (2959175562895,2964435017925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14828724917206,14855796993006), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50121489992947779/200000000000000000:ℚ) (1320536617610,1324441183431)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474)⟩,⟨powerIntervalFromScaled (28896321952980489/200000000000000000:ℚ) (589979485120,592419608910), powerIntervalFromScaled (400435000137498481/1000000000000000000:ℚ) (2621314205635,2626437478461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271)⟩,⟨powerIntervalFromScaled (16820978797040489/200000000000000000:ℚ) (267333470324,268749210776), powerIntervalFromScaled (323961843386998481/1000000000000000000:ℚ) (1922519038316,1927147676923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19175867300418,19233754422746)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38327149052459511/200000000000000000:ℚ) (891845701997,894994854389)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16546157360129,16584777029709)⟩,⟨powerIntervalFromScaled (5870128562361929/31250000000000000:ℚ) (866149327089,869244803918), powerIntervalFromScaled (162548167507953941/500000000000000000:ℚ) (1932376454772,1937014379287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989)⟩,⟨powerIntervalFromScaled (4263137005236929/31250000000000000:ℚ) (542450871007,544761139823), powerIntervalFromScaled (132565430578853941/500000000000000000:ℚ) (1433982153922,1438049305345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19175867300418,19233754422746), powerIntervalFromScaled (11795635769/8565824000:ℚ) (19958907572064,20022868219461)⟩,⟨powerIntervalFromScaled (4304047721446059/500000000000000000:ℚ) (9524573413,9621689711), powerIntervalFromScaled (4873906405613071/31250000000000000:ℚ) (659824789635,662445692097)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16546157360129,16584777029709), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745)⟩,⟨powerIntervalFromScaled (88133396021236737/500000000000000000:ℚ) (789178712701,792106604877), powerIntervalFromScaled (31821128015496589/100000000000000000:ℚ) (1872799556826,1877380226152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989), powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058)⟩,⟨powerIntervalFromScaled (67118584355586737/500000000000000000:ℚ) (529797840054,532072533562), powerIntervalFromScaled (26714733177346589/100000000000000000:ℚ) (1449965642728,1454054622767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (19958907572064,20022868219461), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20758802625190,20829115529312)⟩,⟨powerIntervalFromScaled (2306374103853411/100000000000000000:ℚ) (40274194306,40599389317), powerIntervalFromScaled (87629596607113263/500000000000000000:ℚ) (782587729465,785500775857)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18010745703841,18059873813021)⟩,⟨powerIntervalFromScaled (8285593238466413/50000000000000000:ℚ) (721013234088,723783572400), powerIntervalFromScaled (62472989784708871/200000000000000000:ℚ) (1822676749587,1827207109798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909)⟩,⟨powerIntervalFromScaled (6675979994026413/50000000000000000:ℚ) (525659786984,527922750534), powerIntervalFromScaled (54127404016728871/200000000000000000:ℚ) (1477758617277,1481884943082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20758802625190,20829115529312), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21575601593246,21652549424705)⟩,⟨powerIntervalFromScaled (7300782892651129/200000000000000000:ℚ) (78841675419,79400465792), powerIntervalFromScaled (9677784819953587/50000000000000000:ℚ) (904947803095,908123905175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18010745703841,18059873813021), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603)⟩,⟨powerIntervalFromScaled (156190573277742821/1000000000000000000:ℚ) (661221345112,663845747984), powerIntervalFromScaled (153783634973507473/500000000000000000:ℚ) (1781867297955,1786355213339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649)⟩,⟨powerIntervalFromScaled (134281007073142821/1000000000000000000:ℚ) (530050978365,532326387895), powerIntervalFromScaled (137805915019557473/500000000000000000:ℚ) (1517667000982,1521845620778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21575601593246,21652549424705), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22409352871122,22493222189704)⟩,⟨powerIntervalFromScaled (24459159496742527/500000000000000000:ℚ) (120988858354,121770293216), powerIntervalFromScaled (210842894032357179/1000000000000000000:ℚ) (1025597632833,1029009354752)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392)⟩,⟨powerIntervalFromScaled (36928438782702027/250000000000000000:ℚ) (609387575849,611879088446), powerIntervalFromScaled (303827823719193769/1000000000000000000:ℚ) (1750262778696,1754716887094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678)⟩,⟨powerIntervalFromScaled (34133568700552027/250000000000000000:ℚ) (543113524352,545425644304), powerIntervalFromScaled (282083277036293769/1000000000000000000:ℚ) (1570082255013,1574327235246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22409352871122,22493222189704), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23260104139039,23351185345398)⟩,⟨powerIntervalFromScaled (60297018574206231/1000000000000000000:ℚ) (164292593823,165279955911), powerIntervalFromScaled (56777395442447973/250000000000000000:ℚ) (1143395075686,1147016775755)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19935617346878,19999395250806)⟩,⟨powerIntervalFromScaled (90182249574866191/500000000000000000:ℚ) (816162339256,819150178552), powerIntervalFromScaled (8232529829713179/31250000000000000:ℚ) (1420630424547,1424679142226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981)⟩,⟨powerIntervalFromScaled (87359230366116191/500000000000000000:ℚ) (779057868807,781962931086), powerIntervalFromScaled (7885862547663179/31250000000000000:ℚ) (1333972726500,1337897268648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23260104139039,23351185345398), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23691869479530,23786666717431)⟩,⟨powerIntervalFromScaled (1692895706601223/15625000000000000:ℚ) (387224687118,389065069148), powerIntervalFromScaled (99181323756383809/500000000000000000:ℚ) (938015139711,941258034152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19935617346878,19999395250806), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (130909132656212769/500000000000000000:ℚ) (1407847031293,1411877928189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (128108102053812769/500000000000000000:ℚ) (1363996791208,1367965260684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23691869479530,23786666717431), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (56903473976387231/500000000000000000:ℚ) (416111651897,418045461126), powerIntervalFromScaled (205155518373702483/1000000000000000000:ℚ) (985378778409,988714389077)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T18Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T18Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (167256431166395673/200000000000000000:ℚ) (7698481426003,7701418505712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (173606784454835673/200000000000000000:ℚ) (8129830010044,8132285087100)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835)⟩,⟨powerIntervalFromScaled (553688119057688151/1000000000000000000:ℚ) (4211206161486,4216520721756), powerIntervalFromScaled (150504269650231719/200000000000000000:ℚ) (6597077928409,6601080934955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713)⟩,⟨powerIntervalFromScaled (710514962569888151/1000000000000000000:ℚ) (6065367640930,6069791791690), powerIntervalFromScaled (178546568925151719/200000000000000000:ℚ) (8470467861441,8472518643618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2717122258963,2733486743577)⟩,⟨powerIntervalFromScaled (602013620083488151/1000000000000000000:ℚ) (4759619163163,4764775112886), powerIntervalFromScaled (161300184303931719/200000000000000000:ℚ) (7300731571818,7304081939394)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574)⟩,⟨powerIntervalFromScaled (626368455961382913/1000000000000000000:ℚ) (5043936808288,5048973535475), powerIntervalFromScaled (89666573868789613/125000000000000000:ℚ) (6150699748264,6155060738232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2010385894024,2025303541951)⟩,⟨powerIntervalFromScaled (789610349423682913/1000000000000000000:ℚ) (7078133877640,7081701866220), powerIntervalFromScaled (109230605037839613/125000000000000000:ℚ) (8209573366940,8211935630834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2717122258963,2733486743577), powerIntervalFromScaled (894817157/1511616000:ℚ) (3205349752860,3222200022972)⟩,⟨powerIntervalFromScaled (669920701321582913/1000000000000000000:ℚ) (5565173073074,5569931433369), powerIntervalFromScaled (95701232021064613/125000000000000000:ℚ) (6765615172895,6769471404277)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3640730889908,3657722476574), powerIntervalFromScaled (331943657/513949440:ℚ) (3872687290808,3889654176113)⟩,⟨powerIntervalFromScaled (323649706243171109/500000000000000000:ℚ) (5292415375543,5297328724567), powerIntervalFromScaled (69171829646516269/100000000000000000:ℚ) (5832066141459,5836653971837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2010385894024,2025303541951), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2213969405417,2229406471433)⟩,⟨powerIntervalFromScaled (406662091477171109/500000000000000000:ℚ) (7391270483362,7394529490086), powerIntervalFromScaled (85475279605356269/100000000000000000:ℚ) (7948500758294,7951162625208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3205349752860,3222200022972), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3465836120250,3482801508487)⟩,⟨powerIntervalFromScaled (343992339624471109/500000000000000000:ℚ) (5786070910132,5790689421646), powerIntervalFromScaled (73525641016996269/100000000000000000:ℚ) (6376831473512,6381016805135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3872687290808,3889654176113), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (128389502468387291/200000000000000000:ℚ) (5228521855643,5233468586834), powerIntervalFromScaled (684738665483430903/1000000000000000000:ℚ) (5746176349022,5750821040838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2213969405417,2229406471433), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203)⟩,⟨powerIntervalFromScaled (162093332330207291/200000000000000000:ℚ) (7353310619402,7356608128449), powerIntervalFromScaled (850610454022530903/1000000000000000000:ℚ) (7892210131973,7894934974030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3465836120250,3482801508487), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3737327820031,3754317153908)⟩,⟨powerIntervalFromScaled (135888363756107291/200000000000000000:ℚ) (5681264289494,5685950715032), powerIntervalFromScaled (725423782539230903/1000000000000000000:ℚ) (6252460422357,6256743838093)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121)⟩,⟨powerIntervalFromScaled (126714525589308469/200000000000000000:ℚ) (5129032881495,5134029321301), powerIntervalFromScaled (674776253859170461/1000000000000000000:ℚ) (5624282174731,5629004345122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203), powerIntervalFromScaled (371798021/685265920:ℚ) (2653090287747,2669362471138)⟩,⟨powerIntervalFromScaled (160858769448968469/200000000000000000:ℚ) (7271521242247,7274900737300), powerIntervalFromScaled (843197016437270461/1000000000000000000:ℚ) (7791784988831,7794620726353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3737327820031,3754317153908), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4019890077760,4036807828959)⟩,⟨powerIntervalFromScaled (133509862292548469/200000000000000000:ℚ) (5536376862941,5541152523026), powerIntervalFromScaled (712282082247570461/1000000000000000000:ℚ) (6087449368315,6091857341505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4359863845053,4376574664121), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217)⟩,⟨powerIntervalFromScaled (622213556897663691/1000000000000000000:ℚ) (4995064212601,5000123133908), powerIntervalFromScaled (8273463775671213/12500000000000000:ℚ) (5467690342960,5472506384121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2653090287747,2669362471138), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623)⟩,⟨powerIntervalFromScaled (794840897857063691/1000000000000000000:ℚ) (7146832992792,7150334891601), powerIntervalFromScaled (10406930722303713/12500000000000000:ℚ) (7648330657783,7651321529614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4019890077760,4036807828959), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4313586294642,4330332680618)⟩,⟨powerIntervalFromScaled (652343369057563691/1000000000000000000:ℚ) (5352856836888,5357737572254), powerIntervalFromScaled (8698430984787463/12500000000000000:ℚ) (5883402383337,5887955345751)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217), powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250)⟩,⟨powerIntervalFromScaled (116170045684586097/200000000000000000:ℚ) (4516839003422,4522077207685), powerIntervalFromScaled (163450277437027149/250000000000000000:ℚ) (5370365278222,5375236379887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277)⟩,⟨powerIntervalFromScaled (151277636384046097/200000000000000000:ℚ) (6646730004366,6650690414853), powerIntervalFromScaled (206609698129827149/250000000000000000:ℚ) (7566278317750,7569356165075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4313586294642,4330332680618), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4934625732389,4950713498778)⟩,⟨powerIntervalFromScaled (120457729094026097/200000000000000000:ℚ) (4762800560576,4767955310535), powerIntervalFromScaled (170989525364602149/250000000000000000:ℚ) (5736596000187,5741246918985)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (306378812312362769/500000000000000000:ℚ) (4884400660770,4889507249995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (394206218887112769/500000000000000000:ℚ) (7062429834583,7066012794657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4934625732389,4950713498778), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (317113713380662769/500000000000000000:ℚ) (5136789709479,5141782374076)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7605223756910,7614823949612)⟩,⟨powerIntervalFromScaled (915519012597/2500000000000:ℚ) (2300113593065,2305048454217), powerIntervalFromScaled (509030971968272057/1000000000000000000:ℚ) (3723725315416,3729093646640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5853271076700,5867735559345)⟩,⟨powerIntervalFromScaled (1081832888131/2000000000000:ℚ) (4069858816363,4075197887579), powerIntervalFromScaled (687010790005672057/1000000000000000000:ℚ) (5774092325183,5778718739731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2301965011/2569747200:ℚ) (7875752273794,7884423869940)⟩,⟨powerIntervalFromScaled (169623806503/500000000000:ℚ) (2056664574501,2061413404660), powerIntervalFromScaled (509030971968272057/1000000000000000000:ℚ) (3723725315416,3729093646640)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7605223756910,7614823949612), powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274)⟩,⟨powerIntervalFromScaled (59206452787497851/250000000000000000:ℚ) (1215662010747,1219403625962), powerIntervalFromScaled (84725505990071531/200000000000000000:ℚ) (2846372036695,2851592620770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5853271076700,5867735559345), powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807)⟩,⟨powerIntervalFromScaled (100834013624172851/250000000000000000:ℚ) (2649143553037,2654280339186), powerIntervalFromScaled (119764559594271531/200000000000000000:ℚ) (4722758076202,4727927700356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2301965011/2569747200:ℚ) (7875752273794,7884423869940), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9626344171592,9628033657549)⟩,⟨powerIntervalFromScaled (44314975830622851/250000000000000000:ℚ) (795692020101,798634504060), powerIntervalFromScaled (79314935652391531/200000000000000000:ℚ) (2584427320571,2589532016787)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807)⟩,⟨powerIntervalFromScaled (125034662255069097/1000000000000000000:ℚ) (477517129882,479640021695), powerIntervalFromScaled (360427304375517087/1000000000000000000:ℚ) (2247194615219,2252092382620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9047206830287,9051382392452)⟩,⟨powerIntervalFromScaled (278234366190569097/1000000000000000000:ℚ) (1538840243214,1543045982606), powerIntervalFromScaled (527553464789017087/1000000000000000000:ℚ) (3923612831917,3928969724659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9626344171592,9628033657549), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11559917350146,11567677869072)⟩,⟨powerIntervalFromScaled (26604818528569097/1000000000000000000:ℚ) (49633540423,50019063341), powerIntervalFromScaled (300604879222017087/1000000000000000000:ℚ) (1723167594455,1727592056678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (6930018212168281/200000000000000000:ℚ) (73053595125,73579543674), powerIntervalFromScaled (321956258250911849/1000000000000000000:ℚ) (1905131915815,1909743995291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9047206830287,9051382392452), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (33835833679248281/200000000000000000:ℚ) (743190370255,746012960268), powerIntervalFromScaled (475297022530111849/1000000000000000000:ℚ) (3368308772077,3373658210492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11559917350146,11567677869072), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (224025970544211849/1000000000000000000:ℚ) (1120754715113,1124337493787)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506)⟩,⟨powerIntervalFromScaled (12293864206084327/200000000000000000:ℚ) (168986545196,169995133156), powerIntervalFromScaled (113504532811321437/500000000000000000:ℚ) (1142654813568,1146275251469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (371798021/342632960:ℚ) (11929777423412,11939526955507)⟩,⟨powerIntervalFromScaled (36864411046064327/200000000000000000:ℚ) (842493961819,845539042194), powerIntervalFromScaled (180413491173871437/500000000000000000:ℚ) (2250841130091,2255741511386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14816331686619,14843323680027)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (21211523444335673/200000000000000000:ℚ) (375321843240,377122824249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860)⟩,⟨powerIntervalFromScaled (41497338334940817/1000000000000000000:ℚ) (95107507025,95755385760), powerIntervalFromScaled (22114620633285791/100000000000000000:ℚ) (1099740883038,1103286938904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11929777423412,11939526955507), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610)⟩,⟨powerIntervalFromScaled (151232282759940817/1000000000000000000:ℚ) (630739890226,633286896344), powerIntervalFromScaled (34330492337035791/100000000000000000:ℚ) (2092748712711,2097527657894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14816331686619,14843323680027), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15998617350289,16033460912579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (152095505936959183/1000000000000000000:ℚ) (636013828906,638574377543)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268)⟩,⟨powerIntervalFromScaled (1537113408806861/20000000000000000:ℚ) (234306930968,235593070503), powerIntervalFromScaled (87084882747415223/500000000000000000:ℚ) (775481194132,778378142568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13529850878845,13548800498915)⟩,⟨powerIntervalFromScaled (3589734427512861/20000000000000000:ℚ) (810357991221,813333047085), powerIntervalFromScaled (141623192351965223/500000000000000000:ℚ) (1579562342169,1583819049309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15998617350289,16033460912579), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16608071811684,16647123842486)⟩,⟨powerIntervalFromScaled (9083985906734777/500000000000000000:ℚ) (28407289859,28651246427), powerIntervalFromScaled (2606912259629139/20000000000000000:ℚ) (507479887456,509690747706)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437)⟩,⟨powerIntervalFromScaled (36828773462576573/500000000000000000:ℚ) (220181483388,221410162751), powerIntervalFromScaled (174701343659017887/1000000000000000000:ℚ) (778946212331,781851021677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13529850878845,13548800498915), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14087296416572,14109663933624)⟩,⟨powerIntervalFromScaled (84409533353226573/500000000000000000:ℚ) (740877253462,743694439215), powerIntervalFromScaled (276699189904017887/1000000000000000000:ℚ) (1526434615108,1530624516823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16608071811684,16647123842486), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17229779376875,17273231915434)⟩,⟨powerIntervalFromScaled (31122903379882113/1000000000000000000:ℚ) (62435559041,62899468101), powerIntervalFromScaled (73768865737273427/500000000000000000:ℚ) (608325495960,610814220020)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084)⟩,⟨powerIntervalFromScaled (72200962786162363/1000000000000000000:ℚ) (213840848435,215043308425), powerIntervalFromScaled (88492696671737539/500000000000000000:ℚ) (793889956121,796828410735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14087296416572,14109663933624), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14656846547688,14682812307052)⟩,⟨powerIntervalFromScaled (159525626889362363/1000000000000000000:ℚ) (681978192789,684654118386), powerIntervalFromScaled (135771922197137539/500000000000000000:ℚ) (1485008138094,1489144079066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17229779376875,17273231915434), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17863773448710,17911821181231)⟩,⟨powerIntervalFromScaled (21352225818012461/500000000000000000:ℚ) (99182018124,99851544113), powerIntervalFromScaled (163375260528537637/1000000000000000000:ℚ) (706188576659,708923432264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221)⟩,⟨powerIntervalFromScaled (580035244920579/8000000000000000:ℚ) (215156921119,216364845621), powerIntervalFromScaled (36207683683347779/200000000000000000:ℚ) (820627549471,823625181816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14656846547688,14682812307052), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886)⟩,⟨powerIntervalFromScaled (1212985877988579/8000000000000000:ℚ) (633126724331,635679867361), powerIntervalFromScaled (53559057383307779/200000000000000000:ℚ) (1455113527339,1459209482916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17863773448710,17911821181231), powerIntervalFromScaled (100510561/75580800:ℚ) (18510086959952,18562927188348)⟩,⟨powerIntervalFromScaled (10579480637132221/200000000000000000:ℚ) (135653729345,136507103656), powerIntervalFromScaled (1422728671181021/8000000000000000:ℚ) (799511535004,802462539545)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16277666000145,16314423289390)⟩,⟨powerIntervalFromScaled (20059473614660489/200000000000000000:ℚ) (345878511682,347579616916), powerIntervalFromScaled (158625001807603023/1000000000000000000:ℚ) (676352851361,679014906144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886), powerIntervalFromScaled (42013176373/34263296000:ℚ) (15533945564950,15565652931682)⟩,⟨powerIntervalFromScaled (35034880768820489/200000000000000000:ℚ) (782033897110,784945692343), powerIntervalFromScaled (237216565400203023/1000000000000000000:ℚ) (1218597541577,1222343892597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18510086959952,18562927188348), powerIntervalFromScaled (137809757023/102789888000:ℚ) (18837873671823,18893184945451)⟩,⟨powerIntervalFromScaled (89938444244196977/1000000000000000000:ℚ) (294890526150,296409791845), powerIntervalFromScaled (31515759506559511/200000000000000000:ℚ) (669836759990,672482662031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16277666000145,16314423289390), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515)⟩,⟨powerIntervalFromScaled (51113455981182049/500000000000000000:ℚ) (355656402926,357391068138), powerIntervalFromScaled (40388733073948693/250000000000000000:ℚ) (694707209210,697414272117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42013176373/34263296000:ℚ) (15533945564950,15565652931682), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15832402415806,15866116825833)⟩,⟨powerIntervalFromScaled (86384651465282049/500000000000000000:ℚ) (766375919139,769252102775), powerIntervalFromScaled (58981743953823693/250000000000000000:ℚ) (1208918045828,1212648741950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (18837873671823,18893184945451), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19168752387535,19226584999041)⟩,⟨powerIntervalFromScaled (23616458718001307/250000000000000000:ℚ) (316858190048,318457262498), powerIntervalFromScaled (81638757195117951/500000000000000000:ℚ) (705570550045,708303916595)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16790495116342,16830827287220)⟩,⟨powerIntervalFromScaled (5230375690088451/50000000000000000:ℚ) (367838181151,369614107876), powerIntervalFromScaled (3298693032140557/20000000000000000:ℚ) (716071368249,718829928209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15832402415806,15866116825833), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16133911716132,16169680323520)⟩,⟨powerIntervalFromScaled (8536110508588451/50000000000000000:ℚ) (753127905180,755973593478), powerIntervalFromScaled (4699913638100557/20000000000000000:ℚ) (1201943080439,1205662425643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19168752387535,19226584999041), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19502727097713,19563131658295)⟩,⟨powerIntervalFromScaled (1972786305357443/20000000000000000:ℚ) (337545621465,339217807458), powerIntervalFromScaled (8431146165286549/50000000000000000:ℚ) (739618284696,742432524618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16790495116342,16830827287220), powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351)⟩,⟨powerIntervalFromScaled (53720603896056269/500000000000000000:ℚ) (382506555490,384331384447), powerIntervalFromScaled (168766018103598481/1000000000000000000:ℚ) (740536688116,743353077297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16133911716132,16169680323520), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271)⟩,⟨powerIntervalFromScaled (84517481600056269/500000000000000000:ℚ) (742263792827,745084219292), powerIntervalFromScaled (234424358124598481/1000000000000000000:ℚ) (1197670452612,1201382815449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19502727097713,19563131658295), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19839801766158,19902829203770)⟩,⟨powerIntervalFromScaled (102457180033501519/1000000000000000000:ℚ) (356829026829,358567690124), powerIntervalFromScaled (86806577074893731/500000000000000000:ℚ) (771858244397,774746949430)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17311876718337,17355918251179)⟩,⟨powerIntervalFromScaled (3460312245268179/31250000000000000:ℚ) (399756454459,401637741103), powerIntervalFromScaled (173050857242856023/1000000000000000000:ℚ) (768203743816,771084108475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16746104708069,16786124518493)⟩,⟨powerIntervalFromScaled (5240917659911929/31250000000000000:ℚ) (733763444496,736563943573), powerIntervalFromScaled (234214647701556023/1000000000000000000:ℚ) (1196103347992,1199813144276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19839801766158,19902829203770), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20179980330237,20245681887816)⟩,⟨powerIntervalFromScaled (105917755473043977/1000000000000000000:ℚ) (374597971479,376396538672), powerIntervalFromScaled (2785099559611223/15625000000000000:ℚ) (802178507736,805135445946)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17311876718337,17355918251179), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603)⟩,⟨powerIntervalFromScaled (715473930798007/6250000000000000:ℚ) (419694373883,421639561672), powerIntervalFromScaled (88895481382603941/500000000000000000:ℚ) (799181911244,802132181513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16746104708069,16786124518493), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989)⟩,⟨powerIntervalFromScaled (1042169911181757/6250000000000000:ℚ) (727612945285,730398936070), powerIntervalFromScaled (117184081896003941/500000000000000000:ℚ) (1197250465128,1200962140417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20179980330237,20245681887816), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20523266701269,20591693934983)⟩,⟨powerIntervalFromScaled (54509699212396059/500000000000000000:ℚ) (390754222718,392606184624), powerIntervalFromScaled (1140754843189493/6250000000000000:ℚ) (830476331241,833495438561)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17841830201483,17889717114343)⟩,⟨powerIntervalFromScaled (59340324141336737/500000000000000000:ℚ) (442437663819,444454055200), powerIntervalFromScaled (9149404890884751/50000000000000000:ℚ) (833588925850,836614784495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17370558318789,17415021966472)⟩,⟨powerIntervalFromScaled (83075081534886737/500000000000000000:ℚ) (723804867848,726581837782), powerIntervalFromScaled (11744324528764751/50000000000000000:ℚ) (1201126124212,1204844136057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20523266701269,20591693934983), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20869664764901,20940869542423)⟩,⟨powerIntervalFromScaled (5588024757860249/50000000000000000:ℚ) (405210841733,407109751295), powerIntervalFromScaled (93217297262663263/500000000000000000:ℚ) (856657636644,859733006834)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17841830201483,17889717114343), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140)⟩,⟨powerIntervalFromScaled (61673173325216809/500000000000000000:ℚ) (468113779650,470208504856), powerIntervalFromScaled (18864399601956589/100000000000000000:ℚ) (871550424339,874657274567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17370558318789,17415021966472), powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058)⟩,⟨powerIntervalFromScaled (82960001979316809/500000000000000000:ℚ) (722338500055,725111988548), powerIntervalFromScaled (23577118428896589/100000000000000000:ℚ) (1207750349201,1211479149143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20869664764901,20940869542423), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21219178381468,21293212880272)⟩,⟨powerIntervalFromScaled (11413946032223411/100000000000000000:ℚ) (417891470366,419830937833), powerIntervalFromScaled (94993046531383191/500000000000000000:ℚ) (880636587058,883762460335)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18380374733430,18432244566938)⟩,⟨powerIntervalFromScaled (6423739468881413/50000000000000000:ℚ) (496859520002,499039503818), powerIntervalFromScaled (24345045308909561/125000000000000000:ℚ) (913199478422,916392410831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18007305844691,18056408603749)⟩,⟨powerIntervalFromScaled (8302919284826413/50000000000000000:ℚ) (723220031788,725995613729), powerIntervalFromScaled (29627971776309561/125000000000000000:ℚ) (1217148922916,1220892938215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21219178381468,21293212880272), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21571811386359,21648728092036)⟩,⟨powerIntervalFromScaled (14519341995527939/125000000000000000:ℚ) (428729774045,430703459996), powerIntervalFromScaled (9658678156608587/50000000000000000:ℚ) (902335237766,905505988320)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18380374733430,18432244566938), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077)⟩,⟨powerIntervalFromScaled (134067811487043151/1000000000000000000:ℚ) (528820270701,531092197414), powerIntervalFromScaled (40267774942548871/200000000000000000:ℚ) (958676128559,961959887321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18007305844691,18056408603749), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909)⟩,⟨powerIntervalFromScaled (166566956803843151/1000000000000000000:ℚ) (726462698099,729245967173), powerIntervalFromScaled (47729152717328871/200000000000000000:ℚ) (1229353415077,1233117030153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21571811386359,21648728092036), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21927567590361,22007419294960)⟩,⟨powerIntervalFromScaled (23560958116031129/200000000000000000:ℚ) (437669012903,439670619544), powerIntervalFromScaled (195995326501256849/1000000000000000000:ℚ) (921683250536,924893373078)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18927529259897,18983521062467)⟩,⟨powerIntervalFromScaled (140127218691342821/1000000000000000000:ℚ) (564149270288,566519547072), powerIntervalFromScaled (208381183634211909/1000000000000000000:ℚ) (1008126924449,1011505872843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18656380115340,18710319868723)⟩,⟨powerIntervalFromScaled (167447338065742821/1000000000000000000:ℚ) (732086876865,734883428618), powerIntervalFromScaled (240638630517911909/1000000000000000000:ℚ) (1244401183695,1248188721262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21927567590361,22007419294960), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22286450780006,22369290580395)⟩,⟨powerIntervalFromScaled (119088118226188091/1000000000000000000:ℚ) (444661720744,446684981838), powerIntervalFromScaled (198449733101457179/1000000000000000000:ℚ) (938617662815,941861758300)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18927529259897,18983521062467), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777)⟩,⟨powerIntervalFromScaled (36663697088730643/250000000000000000:ℚ) (603006908803,605481627805), powerIntervalFromScaled (107944457170707473/500000000000000000:ℚ) (1061704477770,1065182563197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18656380115340,18710319868723), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649)⟩,⟨powerIntervalFromScaled (42175280866930643/250000000000000000:ℚ) (740120140123,742935554700), powerIntervalFromScaled (121501914398557473/500000000000000000:ℚ) (1262335350626,1266151052512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22286450780006,22369290580395), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22648464717907,22734346014149)⟩,⟨powerIntervalFromScaled (60001618834742527/500000000000000000:ℚ) (449669477230,451708146941), powerIntervalFromScaled (50133790020569357/250000000000000000:ℚ) (953082705046,956355465681)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19483312510228,19543566823601)⟩,⟨powerIntervalFromScaled (38413067602477027/250000000000000000:ℚ) (645560068055,648144967452), powerIntervalFromScaled (22386366697901169/100000000000000000:ℚ) (1119567031541,1123147750122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649), powerIntervalFromScaled (371798021/274106368:ℚ) (19317813507567,19376790716862)⟩,⟨powerIntervalFromScaled (42582470270952027/250000000000000000:ℚ) (750597259329,753437083817), powerIntervalFromScaled (24574278870731169/100000000000000000:ℚ) (1283204752474,1287052760101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22648464717907,22734346014149), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23013613143081,23102589636843)⟩,⟨powerIntervalFromScaled (12054869158168831/100000000000000000:ℚ) (452662762954,454710603842), powerIntervalFromScaled (50562502728572973/250000000000000000:ℚ) (965029660929,968325854558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19483312510228,19543566823601), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635)⟩,⟨powerIntervalFromScaled (32224277645415051/200000000000000000:ℚ) (691981508492,694681932781), powerIntervalFromScaled (232307017515193769/1000000000000000000:ℚ) (1181878049329,1185564410217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19317813507567,19376790716862), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678)⟩,⟨powerIntervalFromScaled (34467030784555051/200000000000000000:ℚ) (763560165831,766429896151), powerIntervalFromScaled (248856917781293769/1000000000000000000:ℚ) (1307063868380,1310948202913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23013613143081,23102589636843), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23381899771279,23474025464247)⟩,⟨powerIntervalFromScaled (120723045770106231/1000000000000000000:ℚ) (453620890498,455671660882), powerIntervalFromScaled (40718542906824949/200000000000000000:ℚ) (974416766591,977731220523)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20047743002728,20112401847846)⟩,⟨powerIntervalFromScaled (84531919722866191/500000000000000000:ℚ) (742449305236,745270165005), powerIntervalFromScaled (7538141202813179/31250000000000000:ℚ) (1248805826561,1252600316069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981)⟩,⟨powerIntervalFromScaled (87359230366116191/500000000000000000:ℚ) (779057868807,781962931086), powerIntervalFromScaled (7885862547663179/31250000000000000:ℚ) (1333972726500,1337897268648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23381899771279,23474025464247), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23753328295294,23848657487618)⟩,⟨powerIntervalFromScaled (1883201381976223/15625000000000000:ℚ) (452532007470,454579448340), powerIntervalFromScaled (102280862265733809/500000000000000000:ℚ) (981209145701,984536730064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20047743002728,20112401847846), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (125302849863712769/500000000000000000:ℚ) (1320523125309,1324427670970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (128108102053812769/500000000000000000:ℚ) (1363996791208,1367965260684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23753328295294,23848657487618), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24127902385273,24226489674025)⟩,⟨powerIntervalFromScaled (59976414764587231/500000000000000000:ℚ) (449393170019,451430991681), powerIntervalFromScaled (205155518373702483/1000000000000000000:ℚ) (985378778409,988714389077)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T18Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T18Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T18Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T18Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T18Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T18Pack4Fast.wy smallRowParametersB6T18Pack4Fast.wz smallRowParametersB6T18Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T19Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8131424273129/8000000000000:ℚ),(7830536273129/8000000000000:ℚ),(-614637/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (183706903553815673/200000000000000000:ℚ) (8831003483690,8832604630570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (229064717714,233085897136), powerIntervalFromScaled (1776981197/6424368000:ℚ) (614921610757,622875475768)⟩,⟨powerIntervalFromScaled (813074746864388151/1000000000000000000:ℚ) (7387954462935,7391216844410), powerIntervalFromScaled (194111448033231719/200000000000000000:ℚ) (9572214644670,9572824974461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929), powerIntervalFromScaled (232871063/642436800:ℚ) (1105729001255,1117006883240)⟩,⟨powerIntervalFromScaled (763661606117188151/1000000000000000000:ℚ) (6740442937194,6744321482845), powerIntervalFromScaled (185066253451471719/200000000000000000:ℚ) (8926765093462,8928243172864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713)⟩,⟨powerIntervalFromScaled (710514962569888151/1000000000000000000:ℚ) (6065367640930,6069791791690), powerIntervalFromScaled (178546568925151719/200000000000000000:ℚ) (8470467861441,8472518643618)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (614921610757,622875475768), powerIntervalFromScaled (1401204777/4282912000:ℚ) (885185994980,895131642503)⟩,⟨powerIntervalFromScaled (902627539368482913/1000000000000000000:ℚ) (8608167322965,8610048963389), powerIntervalFromScaled (121978740123639613/125000000000000000:ℚ) (9648387698135,9648891352696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1105729001255,1117006883240), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1359786819729,1372347353960)⟩,⟨powerIntervalFromScaled (854905968222782913/1000000000000000000:ℚ) (7950584653610,7953244177994), powerIntervalFromScaled (115843647742414613/125000000000000000:ℚ) (8946783720003,8948235882970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2010385894024,2025303541951)⟩,⟨powerIntervalFromScaled (789610349423682913/1000000000000000000:ℚ) (7078133877640,7081701866220), powerIntervalFromScaled (109230605037839613/125000000000000000:ℚ) (8209573366940,8211935630834)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (885185994980,895131642503), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916)⟩,⟨powerIntervalFromScaled (457085288803021109/500000000000000000:ℚ) (8769691071675,8771370220703), powerIntervalFromScaled (983488795066230903/1000000000000000000:ℚ) (9759373157393,9759719818564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1359786819729,1372347353960), powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245)⟩,⟨powerIntervalFromScaled (435327265636571109/500000000000000000:ℚ) (8165762189689,8168175585702), powerIntervalFromScaled (936028712591330903/1000000000000000000:ℚ) (9078145108044,9079425596556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2010385894024,2025303541951), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203)⟩,⟨powerIntervalFromScaled (395928978788671109/500000000000000000:ℚ) (7107628700413,7111168432906), powerIntervalFromScaled (870968805161830903/1000000000000000000:ℚ) (8170074686413,8172483064465)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1209113186067,1220942524916), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721)⟩,⟨powerIntervalFromScaled (182214869457308469/200000000000000000:ℚ) (8726271772055,8728005782107), powerIntervalFromScaled (12211902099403713/12500000000000000:ℚ) (9664625153201,9665105954825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1953915486171,1968672570548)⟩,⟨powerIntervalFromScaled (174872567460768469/200000000000000000:ℚ) (8216693800221,8219047721621), powerIntervalFromScaled (11670326350464963/12500000000000000:ℚ) (9044075641186,9045400922148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623)⟩,⟨powerIntervalFromScaled (156138871019268469/200000000000000000:ℚ) (6961514666912,6965192615923), powerIntervalFromScaled (10688070484319963/12500000000000000:ℚ) (7952485010767,7955142398245)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1588034210795,1601557470721), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734)⟩,⟨powerIntervalFromScaled (178710164894906097/200000000000000000:ℚ) (8481824607380,8483861562258), powerIntervalFromScaled (239128327460777149/250000000000000000:ℚ) (9370260697065,9371149558090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1953915486171,1968672570548), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2294808965365,2310427825952)⟩,⟨powerIntervalFromScaled (173263442550546097/200000000000000000:ℚ) (8106318746024,8108800970818), powerIntervalFromScaled (229981295576377149/250000000000000000:ℚ) (8850570401581,8852146524560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277)⟩,⟨powerIntervalFromScaled (151277636384046097/200000000000000000:ℚ) (6646730004366,6650690414853), powerIntervalFromScaled (206609698129827149/250000000000000000:ℚ) (7566278317750,7569356165075)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2023138822235,2038091708734), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (462688058888362769/500000000000000000:ℚ) (8927398091770,8928875352684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2294808965365,2310427825952), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (449104551731862769/500000000000000000:ℚ) (8546591362965,8548549039251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (394206218887112769/500000000000000000:ℚ) (7062429834583,7066012794657)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (51477517/75580800:ℚ) (4345675068708,4362397034205)⟩,⟨powerIntervalFromScaled (1382900593159/2000000000000:ℚ) (5828760755611,5833350808528), powerIntervalFromScaled (833711317882272057/1000000000000000000:ℚ) (7663883430022,7666857670921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (698613189/1070728000:ℚ) (3959041339307,3975982464754)⟩,⟨powerIntervalFromScaled (3650458767623/5000000000000:ℚ) (6311408048076,6315645420349), powerIntervalFromScaled (833711317882272057/1000000000000000000:ℚ) (7663883430022,7666857670921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5853271076700,5867735559345)⟩,⟨powerIntervalFromScaled (1081832888131/2000000000000:ℚ) (4069858816363,4075197887579), powerIntervalFromScaled (687010790005672057/1000000000000000000:ℚ) (5774092325183,5778718739731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4345675068708,4362397034205), powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913)⟩,⟨powerIntervalFromScaled (137945444696522851/250000000000000000:ℚ) (4190011398062,4195330080332), powerIntervalFromScaled (149916479754111531/200000000000000000:ℚ) (6559419241964,6563454192661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3959041339307,3975982464754), powerIntervalFromScaled (232871063/321218400:ℚ) (4976039178520,4992069695122)⟩,⟨powerIntervalFromScaled (160214074891297851/250000000000000000:ℚ) (5215524613559,5220477996513), powerIntervalFromScaled (157649154342131531/200000000000000000:ℚ) (7060245797864,7063830836068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5853271076700,5867735559345), powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807)⟩,⟨powerIntervalFromScaled (100834013624172851/250000000000000000:ℚ) (2649143553037,2654280339186), powerIntervalFromScaled (119764559594271531/200000000000000000:ℚ) (4722758076202,4727927700356)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5868382977867,5882814902913), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7640048923568,7649532023754)⟩,⟨powerIntervalFromScaled (418419403060369097/1000000000000000000:ℚ) (2795323660453,2800524525365), powerIntervalFromScaled (676400998594517087/1000000000000000000:ℚ) (5644105096656,5648814927143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4976039178520,4992069695122), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6119358795623,6133224190183)⟩,⟨powerIntervalFromScaled (570050186417469097/1000000000000000000:ℚ) (4394504301362,4399776806186), powerIntervalFromScaled (765635378529217087/1000000000000000000:ℚ) (6765945129860,6769801067841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9047206830287,9051382392452)⟩,⟨powerIntervalFromScaled (278234366190569097/1000000000000000000:ℚ) (1538840243214,1543045982606), powerIntervalFromScaled (527553464789017087/1000000000000000000:ℚ) (3923612831917,3928969724659)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7640048923568,7649532023754), powerIntervalFromScaled (159992501/171316480:ℚ) (8620888977926,8626786446105)⟩,⟨powerIntervalFromScaled (79847528690388281/200000000000000000:ℚ) (2609855302230,2614972885829), powerIntervalFromScaled (552789812103190799/1000000000000000000:ℚ) (4201214534520,4206531057407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6119358795623,6133224190183), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6739041093825,6751308836979)⟩,⟨powerIntervalFromScaled (117357080872908281/200000000000000000:ℚ) (4584519187449,4589736331342), powerIntervalFromScaled (704858824897690799/1000000000000000000:ℚ) (5994860187220,5999335206994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9047206830287,9051382392452), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963380257627,9963548704261)⟩,⟨powerIntervalFromScaled (53112283527268281/200000000000000000:ℚ) (1437390236447,1441462064005), powerIntervalFromScaled (412074021431290799/1000000000000000000:ℚ) (2733524875496,2738700046226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8620888977926,8626786446105), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (43562274478440677/125000000000000000:ℚ) (2139224367561,2144040764423), powerIntervalFromScaled (517928807766211849/1000000000000000000:ℚ) (3819334461902,3824699223997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6739041093825,6751308836979), powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350)⟩,⟨powerIntervalFromScaled (71887604133340677/125000000000000000:ℚ) (4451581875656,4456838986480), powerIntervalFromScaled (706113596176311849/1000000000000000000:ℚ) (6010479203844,6014943058670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963380257627,9963548704261), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (27812592579440677/125000000000000000:ℚ) (1109609331255,1113172705145), powerIntervalFromScaled (383679679796111849/1000000000000000000:ℚ) (2462417911087,2467455627760)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10771899564546,10775608317487)⟩,⟨powerIntervalFromScaled (60142783806464327/200000000000000000:ℚ) (1724082100066,1728507572982), powerIntervalFromScaled (243264659955821437/500000000000000000:ℚ) (3485395619984,3490757056236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350), powerIntervalFromScaled (232871063/256974720:ℚ) (8075669171854,8083627042185)⟩,⟨powerIntervalFromScaled (113982409312504327/200000000000000000:ℚ) (4392946454494,4398219364385), powerIntervalFromScaled (357005489001971437/500000000000000000:ℚ) (6109078013855,6113470028251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (371798021/342632960:ℚ) (11929777423412,11939526955507)⟩,⟨powerIntervalFromScaled (36864411046064327/200000000000000000:ℚ) (842493961819,845539042194), powerIntervalFromScaled (180413491173871437/500000000000000000:ℚ) (2250841130091,2255741511386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10771899564546,10775608317487), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779)⟩,⟨powerIntervalFromScaled (256188671943040817/1000000000000000000:ℚ) (1363782369061,1367750528269), powerIntervalFromScaled (45909270925695791/100000000000000000:ℚ) (3201642242371,3206964309892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8075669171854,8083627042185), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8793076784332,8798290168591)⟩,⟨powerIntervalFromScaled (571421568461840817/1000000000000000000:ℚ) (4409979287578,4415247724960), powerIntervalFromScaled (72871574852615791/100000000000000000:ℚ) (6294013522718,6298264565478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11929777423412,11939526955507), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610)⟩,⟨powerIntervalFromScaled (151232282759940817/1000000000000000000:ℚ) (630739890226,633286896344), powerIntervalFromScaled (34330492337035791/100000000000000000:ℚ) (2092748712711,2097527657894)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11940809446179,11950619133779), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13174619829415,13191446940580)⟩,⟨powerIntervalFromScaled (4304441544182861/20000000000000000:ℚ) (1056910283705,1060379662158), powerIntervalFromScaled (435603333170617887/1000000000000000000:ℚ) (2964857223410,2970118468307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8793076784332,8798290168591), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9543508589462,9545563695161)⟩,⟨powerIntervalFromScaled (11596208035020861/20000000000000000:ℚ) (4505014452194,4510256184864), powerIntervalFromScaled (750376599355317887/1000000000000000000:ℚ) (6569589126570,6573615481592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14087296416572,14109663933624)⟩,⟨powerIntervalFromScaled (2468007558094861/20000000000000000:ℚ) (468413797812,470509425925), powerIntervalFromScaled (331236899277017887/1000000000000000000:ℚ) (1986006685642,1990693854637)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13174619829415,13191446940580), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13816011713430,13836702795316)⟩,⟨powerIntervalFromScaled (244136578062962363/1000000000000000000:ℚ) (1270953156893,1274782259715), powerIntervalFromScaled (181405751554987539/500000000000000000:ℚ) (2268974847099,2273888099241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9543508589462,9545563695161), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931175258957,9931491334743)⟩,⟨powerIntervalFromScaled (634657724120262363/1000000000000000000:ℚ) (5141889084739,5146879258193), powerIntervalFromScaled (362961313552637539/500000000000000000:ℚ) (6258751526235,6263030066515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14087296416572,14109663933624), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14656846547688,14682812307052)⟩,⟨powerIntervalFromScaled (159525626889362363/1000000000000000000:ℚ) (681978192789,684654118386), powerIntervalFromScaled (135771922197137539/500000000000000000:ℚ) (1485008138094,1489144079066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13816011713430,13836702795316), powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452)⟩,⟨powerIntervalFromScaled (1828730506335779/8000000000000000:ℚ) (1154325030065,1157965284785), powerIntervalFromScaled (70375754068467779/200000000000000000:ℚ) (2169650872183,2174490987540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931175258957,9931491334743), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10325645173513,10327177188901)⟩,⟨powerIntervalFromScaled (5165871328376579/8000000000000000:ℚ) (5273700333082,5278623577112), powerIntervalFromScaled (148072483157927779/200000000000000000:ℚ) (6441721425995,6445854175140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14656846547688,14682812307052), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886)⟩,⟨powerIntervalFromScaled (1212985877988579/8000000000000000:ℚ) (633126724331,635679867361), powerIntervalFromScaled (53559057383307779/200000000000000000:ℚ) (1455113527339,1459209482916)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14473805296003,14498603216452), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15148057187954,15177209250170)⟩,⟨powerIntervalFromScaled (42803754399060489/200000000000000000:ℚ) (1048276574092,1051730192208), powerIntervalFromScaled (85485250677498693/250000000000000000:ℚ) (2080596380841,2085365286158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10325645173513,10327177188901), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10728048962586,10731539951703)⟩,⟨powerIntervalFromScaled (131717140368400489/200000000000000000:ℚ) (5427958389326,5432797215932), powerIntervalFromScaled (189189253739748693/250000000000000000:ℚ) (6651472156315,6655428470216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15832402415806,15866116825833)⟩,⟨powerIntervalFromScaled (29025602885800489/200000000000000000:ℚ) (593845035445,596295467941), powerIntervalFromScaled (66366961489873693/250000000000000000:ℚ) (1436649349353,1440720161365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15148057187954,15177209250170), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474)⟩,⟨powerIntervalFromScaled (10021607763818451/50000000000000000:ℚ) (952366595878,955637944999), powerIntervalFromScaled (333009810942398481/1000000000000000000:ℚ) (2001577081724,2006278149281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10728048962586,10731539951703), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11138726099401,11144288743490)⟩,⟨powerIntervalFromScaled (33663068408738451/50000000000000000:ℚ) (5605819498245,5610553070202), powerIntervalFromScaled (775010633479198481/1000000000000000000:ℚ) (6887493597247,6891239867125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15832402415806,15866116825833), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271)⟩,⟨powerIntervalFromScaled (7002771974833451/50000000000000000:ℚ) (563726551124,566095670669), powerIntervalFromScaled (264575288157198481/1000000000000000000:ℚ) (1429588284588,1433649389845)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15838822995830,15872580872474), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16546157360129,16584777029709)⟩,⟨powerIntervalFromScaled (5870128562361929/31250000000000000:ℚ) (866149327089,869244803918), powerIntervalFromScaled (162548167507953941/500000000000000000:ℚ) (1932376454772,1937014379287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11138726099401,11144288743490), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11557699639067,11565448396093)⟩,⟨powerIntervalFromScaled (21555530542411929/31250000000000000:ℚ) (5808136231631,5812740090701), powerIntervalFromScaled (397553012329403941/500000000000000000:ℚ) (7150320811658,7153819329382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989)⟩,⟨powerIntervalFromScaled (4263137005236929/31250000000000000:ℚ) (542450871007,544761139823), powerIntervalFromScaled (132565430578853941/500000000000000000:ℚ) (1433982153922,1438049305345)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16546157360129,16584777029709), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745)⟩,⟨powerIntervalFromScaled (88133396021236737/500000000000000000:ℚ) (789178712701,792106604877), powerIntervalFromScaled (31821128015496589/100000000000000000:ℚ) (1872799556826,1877380226152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11557699639067,11565448396093), powerIntervalFromScaled (232871063/214145600:ℚ) (11984992305143,11995043388467)⟩,⟨powerIntervalFromScaled (354074010435136737/500000000000000000:ℚ) (6035830424507,6040276031664), powerIntervalFromScaled (81705705226116589/100000000000000000:ℚ) (7440951709487,7444159896146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989), powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058)⟩,⟨powerIntervalFromScaled (67118584355586737/500000000000000000:ℚ) (529797840054,532072533562), powerIntervalFromScaled (26714733177346589/100000000000000000:ℚ) (1449965642728,1454054622767)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17270113991322,17313855676745), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18010745703841,18059873813021)⟩,⟨powerIntervalFromScaled (8285593238466413/50000000000000000:ℚ) (721013234088,723783572400), powerIntervalFromScaled (62472989784708871/200000000000000000:ℚ) (1822676749587,1827207109798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11984992305143,11995043388467), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12420626499911,12433097857559)⟩,⟨powerIntervalFromScaled (36419473015776413/50000000000000000:ℚ) (6289891036518,6294145308909), powerIntervalFromScaled (168175423508288871/200000000000000000:ℚ) (7760442500621,7763312463474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909)⟩,⟨powerIntervalFromScaled (6675979994026413/50000000000000000:ℚ) (525659786984,527922750534), powerIntervalFromScaled (54127404016728871/200000000000000000:ℚ) (1477758617277,1481884943082)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18010745703841,18059873813021), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603)⟩,⟨powerIntervalFromScaled (156190573277742821/1000000000000000000:ℚ) (661221345112,663845747984), powerIntervalFromScaled (153783634973507473/500000000000000000:ℚ) (1781867297955,1786355213339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12420626499911,12433097857559), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12864624314159,12879635608671)⟩,⟨powerIntervalFromScaled (750515764070942821/1000000000000000000:ℚ) (6571371669665,6575396515702), powerIntervalFromScaled (433289595170007473/500000000000000000:ℚ) (8109905277122,8112383367072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649)⟩,⟨powerIntervalFromScaled (134281007073142821/1000000000000000000:ℚ) (530050978365,532326387895), powerIntervalFromScaled (137805915019557473/500000000000000000:ℚ) (1517667000982,1521845620778)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18768104448188,18822887516603), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19153072463106,19210784986553)⟩,⟨powerIntervalFromScaled (46732613528677027/250000000000000000:ℚ) (859992975855,863075428858), powerIntervalFromScaled (26748733539021169/100000000000000000:ℚ) (1452666189100,1456758831782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12864624314159,12879635608671), powerIntervalFromScaled (232871063/205579776:ℚ) (13089766399089,13106093065899)⟩,⟨powerIntervalFromScaled (199349911545027027/250000000000000000:ℚ) (7180516527039,7183985669603), powerIntervalFromScaled (85783534879311169/100000000000000000:ℚ) (7990471892397,7993086425965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649), powerIntervalFromScaled (371798021/274106368:ℚ) (19317813507567,19376790716862)⟩,⟨powerIntervalFromScaled (42582470270952027/250000000000000000:ℚ) (750597259329,753437083817), powerIntervalFromScaled (24574278870731169/100000000000000000:ℚ) (1283204752474,1287052760101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19153072463106,19210784986553), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392)⟩,⟨powerIntervalFromScaled (36702926850275051/200000000000000000:ℚ) (837100322413,840133777010), powerIntervalFromScaled (265331022227393769/1000000000000000000:ℚ) (1435566216331,1439635542672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13089766399089,13106093065899), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13317007536512,13334680125344)⟩,⟨powerIntervalFromScaled (162068363871235051/200000000000000000:ℚ) (7351653600946,7354952784199), powerIntervalFromScaled (871661628629093769/1000000000000000000:ℚ) (8179584221766,8181981522940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19317813507567,19376790716862), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678)⟩,⟨powerIntervalFromScaled (34467030784555051/200000000000000000:ℚ) (763560165831,766429896151), powerIntervalFromScaled (248856917781293769/1000000000000000000:ℚ) (1307063868380,1310948202913)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19542241341306,19602951976392), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19935617346878,19999395250806)⟩,⟨powerIntervalFromScaled (90182249574866191/500000000000000000:ℚ) (816162339256,819150178552), powerIntervalFromScaled (8232529829713179/31250000000000000:ℚ) (1420630424547,1424679142226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13317007536512,13334680125344), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13546350404253,13565399673722)⟩,⟨powerIntervalFromScaled (411882028429066191/500000000000000000:ℚ) (7530480204176,7533595592191), powerIntervalFromScaled (27686385469694429/31250000000000000:ℚ) (8376679628882,8378843751409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981)⟩,⟨powerIntervalFromScaled (87359230366116191/500000000000000000:ℚ) (779057868807,781962931086), powerIntervalFromScaled (7885862547663179/31250000000000000:ℚ) (1333972726500,1337897268648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19935617346878,19999395250806), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (130909132656212769/500000000000000000:ℚ) (1407847031293,1411877928189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13546350404253,13565399673722), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (837667991149397517/1000000000000000000:ℚ) (7717152259469,7720069190950), powerIntervalFromScaled (450372479787462769/500000000000000000:ℚ) (8581914316755,8583828453909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (128108102053812769/500000000000000000:ℚ) (1363996791208,1367965260684)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T19Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T19Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (167256431166395673/200000000000000000:ℚ) (7698481426003,7701418505712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (175421049843795673/200000000000000000:ℚ) (8254423769592,8256733335724)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835)⟩,⟨powerIntervalFromScaled (553688119057688151/1000000000000000000:ℚ) (4211206161486,4216520721756), powerIntervalFromScaled (150504269650231719/200000000000000000:ℚ) (6597077928409,6601080934955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929), powerIntervalFromScaled (232871063/642436800:ℚ) (1105729001255,1117006883240)⟩,⟨powerIntervalFromScaled (763661606117188151/1000000000000000000:ℚ) (6740442937194,6744321482845), powerIntervalFromScaled (185066253451471719/200000000000000000:ℚ) (8926765093462,8928243172864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713)⟩,⟨powerIntervalFromScaled (710514962569888151/1000000000000000000:ℚ) (6065367640930,6069791791690), powerIntervalFromScaled (178546568925151719/200000000000000000:ℚ) (8470467861441,8472518643618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (579214681789382913/1000000000000000000:ℚ) (4498244550697,4503488283122), powerIntervalFromScaled (752017903449730903/1000000000000000000:ℚ) (6590622118832,6594630623843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1105729001255,1117006883240), powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245)⟩,⟨powerIntervalFromScaled (826530404794282913/1000000000000000000:ℚ) (7567505388943,7570581945086), powerIntervalFromScaled (961434494438730903/1000000000000000000:ℚ) (9440872952844,9441665140517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1634772417621,1648473318713), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203)⟩,⟨powerIntervalFromScaled (747733831098482913/1000000000000000000:ℚ) (6535767311618,6539822164225), powerIntervalFromScaled (908530152802130903/1000000000000000000:ℚ) (8690644908741,8692423698990)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217)⟩,⟨powerIntervalFromScaled (121613402827388469/200000000000000000:ℚ) (4829797980769,4834926748397), powerIntervalFromScaled (8582810952093713/12500000000000000:ℚ) (5769347858857,5773977393623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1642373785218,1656102988245), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1953915486171,1968672570548)⟩,⟨powerIntervalFromScaled (174872567460768469/200000000000000000:ℚ) (8216693800221,8219047721621), powerIntervalFromScaled (11670326350464963/12500000000000000:ℚ) (9044075641186,9045400922148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2428178478134,2444068725203), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623)⟩,⟨powerIntervalFromScaled (156138871019268469/200000000000000000:ℚ) (6961514666912,6965192615923), powerIntervalFromScaled (10688070484319963/12500000000000000:ℚ) (7952485010767,7955142398245)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4615156211745,4631630802217), powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250)⟩,⟨powerIntervalFromScaled (116170045684586097/200000000000000000:ℚ) (4516839003422,4522077207685), powerIntervalFromScaled (163450277437027149/250000000000000000:ℚ) (5370365278222,5375236379887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1953915486171,1968672570548), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2294808965365,2310427825952)⟩,⟨powerIntervalFromScaled (173263442550546097/200000000000000000:ℚ) (8106318746024,8108800970818), powerIntervalFromScaled (229981295576377149/250000000000000000:ℚ) (8850570401581,8852146524560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2888779384033,2905357392623), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277)⟩,⟨powerIntervalFromScaled (151277636384046097/200000000000000000:ℚ) (6646730004366,6650690414853), powerIntervalFromScaled (206609698129827149/250000000000000000:ℚ) (7566278317750,7569356165075)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5149323753755,5165097669250), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (306378812312362769/500000000000000000:ℚ) (4884400660770,4889507249995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2294808965365,2310427825952), powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495)⟩,⟨powerIntervalFromScaled (806769883987527943/1000000000000000000:ℚ) (7304293786165,7307640589970), powerIntervalFromScaled (449104551731862769/500000000000000000:ℚ) (8546591362965,8548549039251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3392775622260,3409718134277), powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171)⟩,⟨powerIntervalFromScaled (660088498119927943/1000000000000000000:ℚ) (5446087934020,5450916416106), powerIntervalFromScaled (394206218887112769/500000000000000000:ℚ) (7062429834583,7066012794657)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7605223756910,7614823949612)⟩,⟨powerIntervalFromScaled (915519012597/2500000000000:ℚ) (2300113593065,2305048454217), powerIntervalFromScaled (509030971968272057/1000000000000000000:ℚ) (3723725315416,3729093646640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3066119398807,3082868582495), powerIntervalFromScaled (698613189/1070728000:ℚ) (3959041339307,3975982464754)⟩,⟨powerIntervalFromScaled (3650458767623/5000000000000:ℚ) (6311408048076,6315645420349), powerIntervalFromScaled (833711317882272057/1000000000000000000:ℚ) (7663883430022,7666857670921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4533124677573,4549682441171), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5853271076700,5867735559345)⟩,⟨powerIntervalFromScaled (1081832888131/2000000000000:ℚ) (4069858816363,4075197887579), powerIntervalFromScaled (687010790005672057/1000000000000000000:ℚ) (5774092325183,5778718739731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7605223756910,7614823949612), powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274)⟩,⟨powerIntervalFromScaled (59206452787497851/250000000000000000:ℚ) (1215662010747,1219403625962), powerIntervalFromScaled (84725505990071531/200000000000000000:ℚ) (2846372036695,2851592620770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3959041339307,3975982464754), powerIntervalFromScaled (232871063/321218400:ℚ) (4976039178520,4992069695122)⟩,⟨powerIntervalFromScaled (160214074891297851/250000000000000000:ℚ) (5215524613559,5220477996513), powerIntervalFromScaled (157649154342131531/200000000000000000:ℚ) (7060245797864,7063830836068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5853271076700,5867735559345), powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807)⟩,⟨powerIntervalFromScaled (100834013624172851/250000000000000000:ℚ) (2649143553037,2654280339186), powerIntervalFromScaled (119764559594271531/200000000000000000:ℚ) (4722758076202,4727927700356)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9028119920057,9032374579274), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807)⟩,⟨powerIntervalFromScaled (125034662255069097/1000000000000000000:ℚ) (477517129882,479640021695), powerIntervalFromScaled (360427304375517087/1000000000000000000:ℚ) (2247194615219,2252092382620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4976039178520,4992069695122), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6119358795623,6133224190183)⟩,⟨powerIntervalFromScaled (570050186417469097/1000000000000000000:ℚ) (4394504301362,4399776806186), powerIntervalFromScaled (765635378529217087/1000000000000000000:ℚ) (6765945129860,6769801067841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7356858315922,7367272145807), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9047206830287,9051382392452)⟩,⟨powerIntervalFromScaled (278234366190569097/1000000000000000000:ℚ) (1538840243214,1543045982606), powerIntervalFromScaled (527553464789017087/1000000000000000000:ℚ) (3923612831917,3928969724659)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10580614473079,10583379431807), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075)⟩,⟨powerIntervalFromScaled (24159898910988281/200000000000000000:ℚ) (454041201183,456093255742), powerIntervalFromScaled (258733257152090799/1000000000000000000:ℚ) (1383644740096,1387641432074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6119358795623,6133224190183), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6739041093825,6751308836979)⟩,⟨powerIntervalFromScaled (117357080872908281/200000000000000000:ℚ) (4584519187449,4589736331342), powerIntervalFromScaled (704858824897690799/1000000000000000000:ℚ) (5994860187220,5999335206994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9047206830287,9051382392452), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963380257627,9963548704261)⟩,⟨powerIntervalFromScaled (53112283527268281/200000000000000000:ℚ) (1437390236447,1441462064005), powerIntervalFromScaled (412074021431290799/1000000000000000000:ℚ) (2733524875496,2738700046226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11404228299947,11411167935075), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (10996457912515677/125000000000000000:ℚ) (285504277745,286988723493), powerIntervalFromScaled (239594875564111849/1000000000000000000:ℚ) (1236512757921,1240287788055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6739041093825,6751308836979), powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350)⟩,⟨powerIntervalFromScaled (71887604133340677/125000000000000000:ℚ) (4451581875656,4456838986480), powerIntervalFromScaled (706113596176311849/1000000000000000000:ℚ) (6010479203844,6014943058670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963380257627,9963548704261), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (27812592579440677/125000000000000000:ℚ) (1109609331255,1113172705145), powerIntervalFromScaled (383679679796111849/1000000000000000000:ℚ) (2462417911087,2467455627760)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506)⟩,⟨powerIntervalFromScaled (12293864206084327/200000000000000000:ℚ) (168986545196,169995133156), powerIntervalFromScaled (113504532811321437/500000000000000000:ℚ) (1142654813568,1146275251469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350), powerIntervalFromScaled (232871063/256974720:ℚ) (8075669171854,8083627042185)⟩,⟨powerIntervalFromScaled (113982409312504327/200000000000000000:ℚ) (4392946454494,4398219364385), powerIntervalFromScaled (357005489001971437/500000000000000000:ℚ) (6109078013855,6113470028251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (371798021/342632960:ℚ) (11929777423412,11939526955507)⟩,⟨powerIntervalFromScaled (36864411046064327/200000000000000000:ℚ) (842493961819,845539042194), powerIntervalFromScaled (180413491173871437/500000000000000000:ℚ) (2250841130091,2255741511386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13151364593787,13168054297506), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860)⟩,⟨powerIntervalFromScaled (41497338334940817/1000000000000000000:ℚ) (95107507025,95755385760), powerIntervalFromScaled (22114620633285791/100000000000000000:ℚ) (1099740883038,1103286938904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8075669171854,8083627042185), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8793076784332,8798290168591)⟩,⟨powerIntervalFromScaled (571421568461840817/1000000000000000000:ℚ) (4409979287578,4415247724960), powerIntervalFromScaled (72871574852615791/100000000000000000:ℚ) (6294013522718,6298264565478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11929777423412,11939526955507), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610)⟩,⟨powerIntervalFromScaled (151232282759940817/1000000000000000000:ℚ) (630739890226,633286896344), powerIntervalFromScaled (34330492337035791/100000000000000000:ℚ) (2092748712711,2097527657894)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14075239977206,14097532469860), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268)⟩,⟨powerIntervalFromScaled (1537113408806861/20000000000000000:ℚ) (234306930968,235593070503), powerIntervalFromScaled (87084882747415223/500000000000000000:ℚ) (775481194132,778378142568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8793076784332,8798290168591), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9164151219092,9167838138063)⟩,⟨powerIntervalFromScaled (12351659149216861/20000000000000000:ℚ) (4940773900391,4945856658601), powerIntervalFromScaled (351193042391115223/500000000000000000:ℚ) (5964117935004,5968614756899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12984473785115,13000183025610), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13529850878845,13548800498915)⟩,⟨powerIntervalFromScaled (3589734427512861/20000000000000000:ℚ) (810357991221,813333047085), powerIntervalFromScaled (141623192351965223/500000000000000000:ℚ) (1579562342169,1583819049309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14549829341295,14575111008268), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437)⟩,⟨powerIntervalFromScaled (36828773462576573/500000000000000000:ℚ) (220181483388,221410162751), powerIntervalFromScaled (174701343659017887/1000000000000000000:ℚ) (778946212331,781851021677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9164151219092,9167838138063), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9543508589462,9545563695161)⟩,⟨powerIntervalFromScaled (312614545276376573/500000000000000000:ℚ) (5030519878236,5035562767368), powerIntervalFromScaled (713269155879317887/1000000000000000000:ℚ) (6099794777316,6104193655082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13529850878845,13548800498915), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14087296416572,14109663933624)⟩,⟨powerIntervalFromScaled (84409533353226573/500000000000000000:ℚ) (740877253462,743694439215), powerIntervalFromScaled (276699189904017887/1000000000000000000:ℚ) (1526434615108,1530624516823)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15032880927080,15061279131437), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084)⟩,⟨powerIntervalFromScaled (72200962786162363/1000000000000000000:ℚ) (213840848435,215043308425), powerIntervalFromScaled (88492696671737539/500000000000000000:ℚ) (793889956121,796828410735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9543508589462,9545563695161), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931175258957,9931491334743)⟩,⟨powerIntervalFromScaled (634657724120262363/1000000000000000000:ℚ) (5141889084739,5146879258193), powerIntervalFromScaled (362961313552637539/500000000000000000:ℚ) (6258751526235,6263030066515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14087296416572,14109663933624), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14656846547688,14682812307052)⟩,⟨powerIntervalFromScaled (159525626889362363/1000000000000000000:ℚ) (681978192789,684654118386), powerIntervalFromScaled (135771922197137539/500000000000000000:ℚ) (1485008138094,1489144079066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15524415232686,15556058948084), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221)⟩,⟨powerIntervalFromScaled (580035244920579/8000000000000000:ℚ) (215156921119,216364845621), powerIntervalFromScaled (36207683683347779/200000000000000000:ℚ) (820627549471,823625181816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931175258957,9931491334743), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10325645173513,10327177188901)⟩,⟨powerIntervalFromScaled (5165871328376579/8000000000000000:ℚ) (5273700333082,5278623577112), powerIntervalFromScaled (148072483157927779/200000000000000000:ℚ) (6441721425995,6445854175140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14656846547688,14682812307052), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886)⟩,⟨powerIntervalFromScaled (1212985877988579/8000000000000000:ℚ) (633126724331,635679867361), powerIntervalFromScaled (53559057383307779/200000000000000000:ℚ) (1455113527339,1459209482916)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16024452499434,16059472293221), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515)⟩,⟨powerIntervalFromScaled (14917124692160489/200000000000000000:ℚ) (224251935673,225497305483), powerIntervalFromScaled (46719070591723693/250000000000000000:ℚ) (859628396656,862710076373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10325645173513,10327177188901), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10728048962586,10731539951703)⟩,⟨powerIntervalFromScaled (131717140368400489/200000000000000000:ℚ) (5427958389326,5432797215932), powerIntervalFromScaled (189189253739748693/250000000000000000:ℚ) (6651472156315,6655428470216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15238536863508,15268284001886), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15832402415806,15866116825833)⟩,⟨powerIntervalFromScaled (29025602885800489/200000000000000000:ℚ) (593845035445,596295467941), powerIntervalFromScaled (66366961489873693/250000000000000000:ℚ) (1436649349353,1440720161365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16533012718786,16571540735515), powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351)⟩,⟨powerIntervalFromScaled (3923084204433451/50000000000000000:ℚ) (241504398393,242819331651), powerIntervalFromScaled (194514257859198481/1000000000000000000:ℚ) (911511794615,914701293677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10728048962586,10731539951703), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11138726099401,11144288743490)⟩,⟨powerIntervalFromScaled (33663068408738451/50000000000000000:ℚ) (5605819498245,5610553070202), powerIntervalFromScaled (775010633479198481/1000000000000000000:ℚ) (6887493597247,6891239867125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15832402415806,15866116825833), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271)⟩,⟨powerIntervalFromScaled (7002771974833451/50000000000000000:ℚ) (563726551124,566095670669), powerIntervalFromScaled (264575288157198481/1000000000000000000:ℚ) (1429588284588,1433649389845)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17050115638999,17092285584351), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603)⟩,⟨powerIntervalFromScaled (2629657103318179/31250000000000000:ℚ) (267538721074,268955247468), powerIntervalFromScaled (101983535349503941/500000000000000000:ℚ) (977039085990,980358617332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11138726099401,11144288743490), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11557699639067,11565448396093)⟩,⟨powerIntervalFromScaled (21555530542411929/31250000000000000:ℚ) (5808136231631,5812740090701), powerIntervalFromScaled (397553012329403941/500000000000000000:ℚ) (7150320811658,7153819329382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16438477734412,16476348030271), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989)⟩,⟨powerIntervalFromScaled (4263137005236929/31250000000000000:ℚ) (542450871007,544761139823), powerIntervalFromScaled (132565430578853941/500000000000000000:ℚ) (1433982153922,1438049305345)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17575780771520,17621727896603), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17841830201483,17889717114343)⟩,⟨powerIntervalFromScaled (59340324141336737/500000000000000000:ℚ) (442437663819,444454055200), powerIntervalFromScaled (9149404890884751/50000000000000000:ℚ) (833588925850,836614784495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11557699639067,11565448396093), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11770304673748,11779189958357)⟩,⟨powerIntervalFromScaled (364866681940636737/500000000000000000:ℚ) (6306876065384,6311117006114), powerIntervalFromScaled (39239810553149751/50000000000000000:ℚ) (7015089870111,7018717653570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17056796843944,17099014327989), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17370558318789,17415021966472)⟩,⟨powerIntervalFromScaled (83075081534886737/500000000000000000:ℚ) (723804867848,726581837782), powerIntervalFromScaled (11744324528764751/50000000000000000:ℚ) (1201126124212,1204844136057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17841830201483,17889717114343), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140)⟩,⟨powerIntervalFromScaled (61673173325216809/500000000000000000:ℚ) (468113779650,470208504856), powerIntervalFromScaled (18864399601956589/100000000000000000:ℚ) (871550424339,874657274567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11770304673748,11779189958357), powerIntervalFromScaled (232871063/214145600:ℚ) (11984992305143,11995043388467)⟩,⟨powerIntervalFromScaled (369915428058866809/500000000000000000:ℚ) (6434956380242,6439094655967), powerIntervalFromScaled (79579654879306589/100000000000000000:ℚ) (7159407381367,7162897078950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17370558318789,17415021966472), powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058)⟩,⟨powerIntervalFromScaled (82960001979316809/500000000000000000:ℚ) (722338500055,725111988548), powerIntervalFromScaled (23577118428896589/100000000000000000:ℚ) (1207750349201,1211479149143)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18110027397113,18159888483140), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18380374733430,18432244566938)⟩,⟨powerIntervalFromScaled (6423739468881413/50000000000000000:ℚ) (496859520002,499039503818), powerIntervalFromScaled (24345045308909561/125000000000000000:ℚ) (913199478422,916392410831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11984992305143,11995043388467), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12201765323578,12213011692937)⟩,⟨powerIntervalFromScaled (37519903838886413/50000000000000000:ℚ) (6569864218148,6573890340341), powerIntervalFromScaled (100907983958534561/125000000000000000:ℚ) (7310837729785,7314177980190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17687393279721,17734151910058), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18007305844691,18056408603749)⟩,⟨powerIntervalFromScaled (8302919284826413/50000000000000000:ℚ) (723220031788,725995613729), powerIntervalFromScaled (29627971776309561/125000000000000000:ℚ) (1217148922916,1220892938215)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18380374733430,18432244566938), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077)⟩,⟨powerIntervalFromScaled (134067811487043151/1000000000000000000:ℚ) (528820270701,531092197414), powerIntervalFromScaled (40267774942548871/200000000000000000:ℚ) (958676128559,961959887321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12201765323578,12213011692937), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12420626499911,12433097857559)⟩,⟨powerIntervalFromScaled (761436817238843151/1000000000000000000:ℚ) (6711734041642,6715637869465), powerIntervalFromScaled (163839963139588871/200000000000000000:ℚ) (7469517556434,7472696303418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18007305844691,18056408603749), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909)⟩,⟨powerIntervalFromScaled (166566956803843151/1000000000000000000:ℚ) (726462698099,729245967173), powerIntervalFromScaled (47729152717328871/200000000000000000:ℚ) (1229353415077,1233117030153)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18652874571757,18706787915077), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18927529259897,18983521062467)⟩,⟨powerIntervalFromScaled (140127218691342821/1000000000000000000:ℚ) (564149270288,566519547072), powerIntervalFromScaled (208381183634211909/1000000000000000000:ℚ) (1008126924449,1011505872843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12420626499911,12433097857559), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12641578585835,12655304847713)⟩,⟨powerIntervalFromScaled (772948840166742821/1000000000000000000:ℚ) (6860704113296,6864474824657), powerIntervalFromScaled (831605990818811909/1000000000000000000:ℚ) (7635586974204,7638591438807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18330300102920,18381796461909), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18656380115340,18710319868723)⟩,⟨powerIntervalFromScaled (167447338065742821/1000000000000000000:ℚ) (732086876865,734883428618), powerIntervalFromScaled (240638630517911909/1000000000000000000:ℚ) (1244401183695,1248188721262)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18927529259897,18983521062467), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777)⟩,⟨powerIntervalFromScaled (36663697088730643/250000000000000000:ℚ) (603006908803,605481627805), powerIntervalFromScaled (107944457170707473/500000000000000000:ℚ) (1061704477770,1065182563197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12641578585835,12655304847713), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12864624314159,12879635608671)⟩,⟨powerIntervalFromScaled (196233970116380643/250000000000000000:ℚ) (7016916408645,7020542471276), powerIntervalFromScaled (422241990873807473/500000000000000000:ℚ) (7809189484447,7812006137274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18656380115340,18710319868723), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649)⟩,⟨powerIntervalFromScaled (42175280866930643/250000000000000000:ℚ) (740120140123,742935554700), powerIntervalFromScaled (121501914398557473/500000000000000000:ℚ) (1262335350626,1266151052512)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19204341132300,19262446529777), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19483312510228,19543566823601)⟩,⟨powerIntervalFromScaled (38413067602477027/250000000000000000:ℚ) (645560068055,648144967452), powerIntervalFromScaled (22386366697901169/100000000000000000:ℚ) (1119567031541,1123147750122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12864624314159,12879635608671), powerIntervalFromScaled (232871063/205579776:ℚ) (13089766399089,13106093065899)⟩,⟨powerIntervalFromScaled (199349911545027027/250000000000000000:ℚ) (7180516527039,7183985669603), powerIntervalFromScaled (85783534879311169/100000000000000000:ℚ) (7990471892397,7993086425965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18985549915017,19041983178649), powerIntervalFromScaled (371798021/274106368:ℚ) (19317813507567,19376790716862)⟩,⟨powerIntervalFromScaled (42582470270952027/250000000000000000:ℚ) (750597259329,753437083817), powerIntervalFromScaled (24574278870731169/100000000000000000:ℚ) (1283204752474,1287052760101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19483312510228,19543566823601), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635)⟩,⟨powerIntervalFromScaled (32224277645415051/200000000000000000:ℚ) (691981508492,694681932781), powerIntervalFromScaled (232307017515193769/1000000000000000000:ℚ) (1181878049329,1185564410217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13089766399089,13106093065899), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13317007536512,13334680125344)⟩,⟨powerIntervalFromScaled (162068363871235051/200000000000000000:ℚ) (7351653600946,7354952784199), powerIntervalFromScaled (871661628629093769/1000000000000000000:ℚ) (8179584221766,8181981522940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19317813507567,19376790716862), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678)⟩,⟨powerIntervalFromScaled (34467030784555051/200000000000000000:ℚ) (763560165831,766429896151), powerIntervalFromScaled (248856917781293769/1000000000000000000:ℚ) (1307063868380,1310948202913)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19764445701914,19826884436635), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20047743002728,20112401847846)⟩,⟨powerIntervalFromScaled (84531919722866191/500000000000000000:ℚ) (742449305236,745270165005), powerIntervalFromScaled (7538141202813179/31250000000000000:ℚ) (1248805826561,1252600316069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13317007536512,13334680125344), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13546350404253,13565399673722)⟩,⟨powerIntervalFromScaled (411882028429066191/500000000000000000:ℚ) (7530480204176,7533595592191), powerIntervalFromScaled (27686385469694429/31250000000000000:ℚ) (8376679628882,8378843751409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19653174871562,19714746779678), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981)⟩,⟨powerIntervalFromScaled (87359230366116191/500000000000000000:ℚ) (779057868807,781962931086), powerIntervalFromScaled (7885862547663179/31250000000000000:ℚ) (1333972726500,1337897268648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20047743002728,20112401847846), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (125302849863712769/500000000000000000:ℚ) (1320523125309,1324427670970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13546350404253,13565399673722), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (837667991149397517/1000000000000000000:ℚ) (7717152259469,7720069190950), powerIntervalFromScaled (450372479787462769/500000000000000000:ℚ) (8581914316755,8583828453909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19991637958926,20055855634981), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (177481296765497517/1000000000000000000:ℚ) (797146333800,800092065197), powerIntervalFromScaled (128108102053812769/500000000000000000:ℚ) (1363996791208,1367965260684)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T19Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T19Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T19Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T19Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T19Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T19Pack4Fast.wy smallRowParametersB6T19Pack4Fast.wz smallRowParametersB6T19Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(409375663/642436800:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7543107273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3509723273129/8000000000000:ℚ)):ℝ)*|v|^p+(((11783/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(409375663/642436800:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8179679273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2478183273129/8000000000000:ℚ)):ℝ)*|v|^p+(((3129/50000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6753542273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6478694273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-124051/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7912246273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6829822273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-449627/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8131424273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7830536273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-614637/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB6T15Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB6T16Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB6T17Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB6T18Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4.smallRow310TriangleB6T19Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
