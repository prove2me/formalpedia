-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_23_24_25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:05:56.130816+00:00
-- url     : https://prove2.me/submissions/a166a550-7db8-4502-b633-a204e679fe92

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

def smallRowParametersB9T23Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(409375663/642436800:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7527935273129/8000000000000:ℚ),(3498583273129/8000000000000:ℚ),(8473/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (943419449/6424368000:ℚ) (146934477496,149780394044)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (978588104797096209/1000000000000000000:ℚ) (9689640493492,9690075802137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (978588104797096209/1000000000000000000:ℚ) (9689640493492,9690075802137)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (943419449/6424368000:ℚ) (146934477496,149780394044), powerIntervalFromScaled (3565897591/17131648000:ℚ) (316528917787,321536067340)⟩,⟨powerIntervalFromScaled (212100379199516113/250000000000000000:ℚ) (7870446160971,7873132196909), powerIntervalFromScaled (232510685838162687/250000000000000000:ℚ) (8997475546198,8998830026545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486), powerIntervalFromScaled (7463809213/25697472000:ℚ) (658801048660,666996539182)⟩,⟨powerIntervalFromScaled (203463867403466113/250000000000000000:ℚ) (7408005543872,7411173189179), powerIntervalFromScaled (226067813573712687/250000000000000000:ℚ) (8636619876707,8638423858526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (257351689/1070728000:ℚ) (434375476884,440612506444)⟩,⟨powerIntervalFromScaled (209123468221916113/250000000000000000:ℚ) (7710057797735,7712915370580), powerIntervalFromScaled (230748731494487687/250000000000000000:ℚ) (8898331667401,8899811734516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3565897591/17131648000:ℚ) (316528917787,321536067340), powerIntervalFromScaled (6924014977/25697472000:ℚ) (558507119470,565879599661)⟩,⟨powerIntervalFromScaled (177325904485618619/200000000000000000:ℚ) (8392284024371,8394380233083), powerIntervalFromScaled (120712858737002571/125000000000000000:ℚ) (9504357329914,9505045800946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (658801048660,666996539182), powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865)⟩,⟨powerIntervalFromScaled (168803296821538619/200000000000000000:ℚ) (7811262196907,7814012077382), powerIntervalFromScaled (116434457101090071/125000000000000000:ℚ) (9017674877502,9019003579906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (434375476884,440612506444), powerIntervalFromScaled (5106487/16730125:ℚ) (734802624069,743574466380)⟩,⟨powerIntervalFromScaled (173772007151238619/200000000000000000:ℚ) (8148412908341,8150790691330), powerIntervalFromScaled (119239776748290071/125000000000000000:ℚ) (9335885097753,9336799302400)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (6924014977/25697472000:ℚ) (558507119470,565879599661), powerIntervalFromScaled (10282132363/34263296000:ℚ) (707878814246,716450803739)⟩,⟨powerIntervalFromScaled (924426035170678621/1000000000000000000:ℚ) (8918435658521,8919890386165), powerIntervalFromScaled (964211681038262577/1000000000000000000:ℚ) (9482987292938,9483704634297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476)⟩,⟨powerIntervalFromScaled (877969840196978621/1000000000000000000:ℚ) (8273155634856,8275390668122), powerIntervalFromScaled (921902534395262577/1000000000000000000:ℚ) (8882995501561,8884494855231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (734802624069,743574466380), powerIntervalFromScaled (144618763/428291200:ℚ) (917631008788,927648028675)⟩,⟨powerIntervalFromScaled (903306312677078621/1000000000000000000:ℚ) (8623198815832,8625019107229), powerIntervalFromScaled (946582130578362577/1000000000000000000:ℚ) (9231487403537,9232539323039)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (10282132363/34263296000:ℚ) (707878814246,716450803739), powerIntervalFromScaled (64843131359/205579776000:ℚ) (789848685631,799015241800)⟩,⟨powerIntervalFromScaled (93900541928791873/100000000000000000:ℚ) (9124052561948,9125244448393), powerIntervalFromScaled (239936160032652863/250000000000000000:ℚ) (9419061034906,9419864329145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1270289877287,1282259738742)⟩,⟨powerIntervalFromScaled (89068096959371873/100000000000000000:ℚ) (8448201454874,8450231668931), powerIntervalFromScaled (228394413123277863/250000000000000000:ℚ) (8766394759489,8768039511646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (917631008788,927648028675), powerIntervalFromScaled (1515651109/4282912000:ℚ) (1017401091094,1028024815309)⟩,⟨powerIntervalFromScaled (91610446193701873/100000000000000000:ℚ) (8801734929620,8803335845147), powerIntervalFromScaled (234692355169102863/250000000000000000:ℚ) (9120712528825,9121908737946)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (64843131359/205579776000:ℚ) (789848685631,799015241800), powerIntervalFromScaled (3399673427/10278988800:ℚ) (876740315198,886494629891)⟩,⟨powerIntervalFromScaled (470397159442556591/500000000000000000:ℚ) (9149382901201,9150541948488), powerIntervalFromScaled (96143617615353903/100000000000000000:ℚ) (9443252067213,9444022907470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1270289877287,1282259738742), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104)⟩,⟨powerIntervalFromScaled (445319531681906591/500000000000000000:ℚ) (8447622476180,8449653376262), powerIntervalFromScaled (91339205698793903/100000000000000000:ℚ) (8763800762703,8765448724526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515651109/4282912000:ℚ) (1017401091094,1028024815309), powerIntervalFromScaled (396278647/1070728000:ℚ) (1122812724635,1134028869295)⟩,⟨powerIntervalFromScaled (458020447472356591/500000000000000000:ℚ) (8800845329899,8802447351384), powerIntervalFromScaled (93868093560723903/100000000000000000:ℚ) (9119460319164,9120658148449)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (3399673427/10278988800:ℚ) (876740315198,886494629891), powerIntervalFromScaled (23714601907/68526592000:ℚ) (968600637648,978933483886)⟩,⟨powerIntervalFromScaled (235376675104394511/250000000000000000:ℚ) (9159476159826,9160622094030), powerIntervalFromScaled (962059580460579907/1000000000000000000:ℚ) (9452172414646,9452931265359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1485475114827,1498406433445)⟩,⟨powerIntervalFromScaled (222389851365419511/250000000000000000:ℚ) (8432710154847,8434758704887), powerIntervalFromScaled (912174847227279907/1000000000000000000:ℚ) (8746794257652,8748463235292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1122812724635,1134028869295), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1233916711702,1245708319972)⟩,⟨powerIntervalFromScaled (228707304202244511/250000000000000000:ℚ) (8783893672749,8785516744206), powerIntervalFromScaled (937452339516879907/1000000000000000000:ℚ) (9102079229125,9103299521537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (23714601907/68526592000:ℚ) (968600637648,978933483886), powerIntervalFromScaled (37147071451/102789888000:ℚ) (1065474877904,1076374678101)⟩,⟨powerIntervalFromScaled (470571817637354619/500000000000000000:ℚ) (9154331696155,9155484315985), powerIntervalFromScaled (240404009992040939/250000000000000000:ℚ) (9445825483467,9446592866110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1485475114827,1498406433445), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423)⟩,⟨powerIntervalFromScaled (443722154821254619/500000000000000000:ℚ) (8403520234544,8405603224557), powerIntervalFromScaled (227482148062565939/250000000000000000:ℚ) (8715437431944,8717145035394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1233916711702,1245708319972), powerIntervalFromScaled (862020773/2141456000:ℚ) (1350762102657,1363109616538)⟩,⟨powerIntervalFromScaled (456235070715504619/500000000000000000:ℚ) (8750919071985,8752582956698), powerIntervalFromScaled (233771108140690939/250000000000000000:ℚ) (9068609517091,9069872932260)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (37147071451/102789888000:ℚ) (1065474877904,1076374678101), powerIntervalFromScaled (77444480083/205579776000:ℚ) (1167406685222,1178859574730)⟩,⟨powerIntervalFromScaled (58731660490549301/62500000000000000:ℚ) (9133978014469,9135157045110), powerIntervalFromScaled (24002679145875857/25000000000000000:ℚ) (9424243957686,9425040306102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1719147005551,1732961303085)⟩,⟨powerIntervalFromScaled (55268524688330551/62500000000000000:ℚ) (8360135437484,8362269348634), powerIntervalFromScaled (22666405181818357/25000000000000000:ℚ) (8669819471073,8671582980562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1350762102657,1363109616538), powerIntervalFromScaled (71740201/171316480:ℚ) (1473396326309,1486277653756)⟩,⟨powerIntervalFromScaled (56810297496636801/62500000000000000:ℚ) (8701993544640,8703717659332), powerIntervalFromScaled (23289461083993357/25000000000000000:ℚ) (9019124372986,9020451223098)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (77444480083/205579776000:ℚ) (1167406685222,1178859574730), powerIntervalFromScaled (1679058693/4282912000:ℚ) (1274438251608,1286428138100)⟩,⟨powerIntervalFromScaled (732185410736789/781250000000000:ℚ) (9098472822885,9099697770263), powerIntervalFromScaled (957535006012715623/1000000000000000000:ℚ) (9387489884160,9388335400314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1719147005551,1732961303085), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435)⟩,⟨powerIntervalFromScaled (5500741266934937/6250000000000000:ℚ) (8302665626078,8304866496431), powerIntervalFromScaled (902360973979815623/1000000000000000000:ℚ) (8610056752420,8611892985545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71740201/171316480:ℚ) (1473396326309,1486277653756), powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627)⟩,⟨powerIntervalFromScaled (5651965944939937/6250000000000000:ℚ) (8637222232586,8639025481713), powerIntervalFromScaled (926936041904015623/1000000000000000000:ℚ) (8953730153968,8955140239814)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (1679058693/4282912000:ℚ) (1274438251608,1286428138100), powerIntervalFromScaled (43447745813/102789888000:ℚ) (1503962762754,1516969730342)⟩,⟨powerIntervalFromScaled (460916532651773787/500000000000000000:ℚ) (8882020500361,8883521078906), powerIntervalFromScaled (240107134872760907/250000000000000000:ℚ) (9428839289085,9429629475737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029)⟩,⟨powerIntervalFromScaled (430774157067423787/500000000000000000:ℚ) (8048722601983,8051212513792), powerIntervalFromScaled (225893260366260907/250000000000000000:ℚ) (8626908005910,8628723792786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1876484306662,1890810103377)⟩,⟨powerIntervalFromScaled (442224514000023787/500000000000000000:ℚ) (8362237412468,8364368863884), powerIntervalFromScaled (231921458518160907/250000000000000000:ℚ) (8964281840640,8965678541839)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (43447745813/102789888000:ℚ) (1503962762754,1516969730342), powerIntervalFromScaled (23299041497/51394944000:ℚ) (1754360525983,1768294802228)⟩,⟨powerIntervalFromScaled (113804137960917291/125000000000000000:ℚ) (8722477136433,8724176082225), powerIntervalFromScaled (948928087576973797/1000000000000000000:ℚ) (9264832006712,9265840121822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141)⟩,⟨powerIntervalFromScaled (105890446887004791/125000000000000000:ℚ) (7853183565034,7855888288600), powerIntervalFromScaled (888838876464573797/1000000000000000000:ℚ) (8422762747184,8424823049935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1876484306662,1890810103377), powerIntervalFromScaled (107041121/214145600:ℚ) (2174960053976,2190094578160)⟩,⟨powerIntervalFromScaled (108531640761767291/125000000000000000:ℚ) (8140123480575,8142510653741), powerIntervalFromScaled (911675933186173797/1000000000000000000:ℚ) (8739826566816,8741504141207)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (23299041497/51394944000:ℚ) (1754360525983,1768294802228), powerIntervalFromScaled (13224689339/25697472000:ℚ) (2318938174719,2334394327779)⟩,⟨powerIntervalFromScaled (108175762554411419/125000000000000000:ℚ) (8101272933130,8103703955481), powerIntervalFromScaled (117578622452670371/125000000000000000:ℚ) (9147040818330,9148202906168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333)⟩,⟨powerIntervalFromScaled (99577372447486419/125000000000000000:ℚ) (7180581595926,7183971170921), powerIntervalFromScaled (109685646737107871/125000000000000000:ℚ) (8266504033034,8268746746008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2174960053976,2190094578160), powerIntervalFromScaled (151167271/267682000:ℚ) (2844755394848,2861057220315)⟩,⟨powerIntervalFromScaled (101592476397711419/125000000000000000:ℚ) (7393218006537,7396400387587), powerIntervalFromScaled (112321128352757871/125000000000000000:ℚ) (8557404450049,8559304265291)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (13224689339/25697472000:ℚ) (2318938174719,2334394327779), powerIntervalFromScaled (409375663/642436800:ℚ) (3710577810122,3727336713011)⟩,⟨powerIntervalFromScaled (371543547816967907/500000000000000000:ℚ) (6488641002980,6492641301927), powerIntervalFromScaled (447898091264162769/500000000000000000:ℚ) (8518966836850,8520912777776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (413555128638212769/500000000000000000:ℚ) (7584398202821,7587386856619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2844755394848,2861057220315), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (421607230257712769/500000000000000000:ℚ) (7800452593716,7803214066228)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/642436800:ℚ) (3710577810122,3727336713011), powerIntervalFromScaled (11337850441/12848736000:ℚ) (7594071811090,7603577842133)⟩,⟨powerIntervalFromScaled (3673322157867/10000000000000:ℚ) (2325175994844,2330014224767), powerIntervalFromScaled (405396090325026213/500000000000000000:ℚ) (7367425274720,7370633257346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080)⟩,⟨powerIntervalFromScaled (70986661273/250000000000:ℚ) (1597986674693,1602167758863), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101)⟩,⟨powerIntervalFromScaled (2257283386899/10000000000000:ℚ) (1143983904671,1147523474699), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (11337850441/12848736000:ℚ) (7594071811090,7603577842133), powerIntervalFromScaled (2414697937/2141456000:ℚ) (13008179039576,13023809714955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (153854423839733887/250000000000000000:ℚ) (4930608996572,4935579503924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132933967412958887/250000000000000000:ℚ) (3985134379523,3990362056789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118322020030333887/250000000000000000:ℚ) (3363419801966,3368645961887)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/2141456000:ℚ) (13008179039576,13023809714955), powerIntervalFromScaled (17638524803/12848736000:ℚ) (20014652807260,20078167796197)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (634698988438996209/1000000000000000000:ℚ) (5157225477289,5162093895636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (681043652270796209/1000000000000000000:ℚ) (5714774881963,5719332967010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (971279269827796209/1000000000000000000:ℚ) (9584405480196,9584985201913)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (17638524803/12848736000:ℚ) (20014652807260,20078167796197), powerIntervalFromScaled (12809128929/8565824000:ℚ) (24138122443705,24235444555299)⟩,⟨powerIntervalFromScaled (32017062088390937/1000000000000000000:ℚ) (66513111899,66989914399), powerIntervalFromScaled (87124444359159049/125000000000000000:ℚ) (5910790100778,5915220267474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683)⟩,⟨powerIntervalFromScaled (78002734630590937/1000000000000000000:ℚ) (243345828280,244637701088), powerIntervalFromScaled (90323291113959049/125000000000000000:ℚ) (6229537897420,6233740417186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085), powerIntervalFromScaled (429021187/267682000:ℚ) (28095868522913,28228711656487)⟩,⟨powerIntervalFromScaled (365886890014790937/1000000000000000000:ℚ) (2311861688777,2316691170943), powerIntervalFromScaled (137040283124009049/125000000000000000:ℚ) (11431204048042,11433386130598)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (12809128929/8565824000:ℚ) (24138122443705,24235444555299), powerIntervalFromScaled (16001022151/10278988800:ℚ) (26357982210333,26474888142340)⟩,⟨powerIntervalFromScaled (307067842011558111/1000000000000000000:ℚ) (1790996613664,1795390965616), powerIntervalFromScaled (679163856948461673/1000000000000000000:ℚ) (5691813003942,5696385453540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338)⟩,⟨powerIntervalFromScaled (332439390016958111/1000000000000000000:ℚ) (2010556802871,2015157787072), powerIntervalFromScaled (692571197948261673/1000000000000000000:ℚ) (5856216618777,5860683342965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (28095868522913,28228711656487), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30646607819509,30803731911515)⟩,⟨powerIntervalFromScaled (702842449932358111/1000000000000000000:ℚ) (5983153193143,5987533780172), powerIntervalFromScaled (1112048233865961673/1000000000000000000:ℚ) (11670485104731,11673057922927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16001022151/10278988800:ℚ) (26357982210333,26474888142340), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (190209110516537231/500000000000000000:ℚ) (2446807529066,2451720716937), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (196852766410637231/500000000000000000:ℚ) (2572280526792,2577262007719), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30646607819509,30803731911515), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (404640390975337231/500000000000000000:ℚ) (7347429102641,7350656844812), powerIntervalFromScaled (311017484095844103/250000000000000000:ℚ) (13739029809522,13745258788908)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T23Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T23Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (380041987/755808000:ℚ) (2203556600725,2218758373215)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54191120964221549/125000000000000000:ℚ) (2959872281893,2965011340337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (221487453/428291200:ℚ) (2343915501633,2359423232671)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54191120964221549/125000000000000000:ℚ) (2959872281893,2965011340337)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (380041987/755808000:ℚ) (2203556600725,2218758373215), powerIntervalFromScaled (4989435291/8565824000:ℚ) (3045235928198,3061738692185)⟩,⟨powerIntervalFromScaled (55232984985665771/250000000000000000:ℚ) (1108748808839,1112228938423), powerIntervalFromScaled (253175759210847427/500000000000000000:ℚ) (3711066573177,3716312017000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495)⟩,⟨powerIntervalFromScaled (79489904977915771/250000000000000000:ℚ) (1884276179004,1888762752797), powerIntervalFromScaled (295780417888147427/500000000000000000:ℚ) (4654677081624,4659751789517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2343915501633,2359423232671), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3297653857312,3314324630847)⟩,⟨powerIntervalFromScaled (48918336519115771/250000000000000000:ℚ) (929030884550,932181786751), powerIntervalFromScaled (246157814165447427/500000000000000000:ℚ) (3562177828418,3567420962596)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (4989435291/8565824000:ℚ) (3045235928198,3061738692185), powerIntervalFromScaled (31983490061/51394944000:ℚ) (3522183690341,3538929794552)⟩,⟨powerIntervalFromScaled (185462564677229513/500000000000000000:ℚ) (2358377455944,2363237027687), powerIntervalFromScaled (126285713010060317/250000000000000000:ℚ) (3698170342561,3703415928022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2503393674859,2519202676289)⟩,⟨powerIntervalFromScaled (236448920590379513/500000000000000000:ℚ) (3359381015363,3364606660105), powerIntervalFromScaled (150502311945585317/250000000000000000:ℚ) (4774911619664,4779943708868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3297653857312,3314324630847), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3841633669238,3858375692401)⟩,⟨powerIntervalFromScaled (169490269784779513/500000000000000000:ℚ) (2068438899502,2073088499497), powerIntervalFromScaled (119975264782210317/250000000000000000:ℚ) (3432091685886,3437325554347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (31983490061/51394944000:ℚ) (3522183690341,3538929794552), powerIntervalFromScaled (4253796047/6424368000:ℚ) (4037213872611,4053893119431)⟩,⟨powerIntervalFromScaled (402442065309894803/1000000000000000000:ℚ) (2655844383566,2660866478570), powerIntervalFromScaled (530043839785196209/1000000000000000000:ℚ) (3966676330630,3971906069244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2503393674859,2519202676289), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (508781062858394803/1000000000000000000:ℚ) (3737031860068,3742276825229), powerIntervalFromScaled (631922841333396209/1000000000000000000:ℚ) (5124400600837,5129284699984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3841633669238,3858375692401), powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716)⟩,⟨powerIntervalFromScaled (363068486181394803/1000000000000000000:ℚ) (2285967681339,2290779836985), powerIntervalFromScaled (498098841895496209/1000000000000000000:ℚ) (3623292926208,3628538060739)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/6424368000:ℚ) (4037213872611,4053893119431), powerIntervalFromScaled (70107615067/102789888000:ℚ) (4309159419576,4325680246580)⟩,⟨powerIntervalFromScaled (111996774718516113/250000000000000000:ℚ) (3104745548108,3109924379469), powerIntervalFromScaled (10220539921971247/20000000000000000:ℚ) (3761085256183,3766329548521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3226061704235,3242694058693)⟩,⟨powerIntervalFromScaled (139071429415691113/250000000000000000:ℚ) (4255940870656,4261124588305), powerIntervalFromScaled (12346838414245247/20000000000000000:ℚ) (4953081053366,4958042088910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4743274582698,4759382810259)⟩,⟨powerIntervalFromScaled (101154210626541113/250000000000000000:ℚ) (2676775652819,2681807329219), powerIntervalFromScaled (9432558005177247/20000000000000000:ℚ) (3346248269675,3351472191358)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (70107615067/102789888000:ℚ) (4309159419576,4325680246580), powerIntervalFromScaled (12025748897/17131648000:ℚ) (4590802141126,4607076732408)⟩,⟨powerIntervalFromScaled (452421154112218721/1000000000000000000:ℚ) (3149608383328,3154797555803), powerIntervalFromScaled (128455062286162687/250000000000000000:ℚ) (3791067717578,3796310864516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3226061704235,3242694058693), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077)⟩,⟨powerIntervalFromScaled (562527146445318721/1000000000000000000:ℚ) (4325673667786,4330842026446), powerIntervalFromScaled (155532505169687687/250000000000000000:ℚ) (5009137649860,5014074426458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4743274582698,4759382810259), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5066963287131,5082645421507)⟩,⟨powerIntervalFromScaled (404864285202318721/1000000000000000000:ℚ) (2679160441219,2684193194427), powerIntervalFromScaled (117602183208112687/250000000000000000:ℚ) (3333655766218,3338877966746)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (12025748897/17131648000:ℚ) (4590802141126,4607076732408), powerIntervalFromScaled (146355865079/205579776000:ℚ) (4735277486101,4751394998670)⟩,⟨powerIntervalFromScaled (93615596505438619/200000000000000000:ℚ) (3309623446507,3314842173925), powerIntervalFromScaled (499723623365820011/1000000000000000000:ℚ) (3640521628469,3645767060416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3625117732751,3641876354737)⟩,⟨powerIntervalFromScaled (115805969384098619/200000000000000000:ℚ) (4511752008375,4516871612713), powerIntervalFromScaled (609876080226420011/1000000000000000000:ℚ) (4866070583312,4871067479724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5066963287131,5082645421507), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5233186669812,5248613121132)⟩,⟨powerIntervalFromScaled (83671234056198619/200000000000000000:ℚ) (2810193433669,2815280774233), powerIntervalFromScaled (452107508765320011/1000000000000000000:ℚ) (3146428359911,3151616829519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (146355865079/205579776000:ℚ) (4735277486101,4751394998670), powerIntervalFromScaled (74201371697/102789888000:ℚ) (4882198017725,4898135269237)⟩,⟨powerIntervalFromScaled (116881609262759051/250000000000000000:ℚ) (3303944452759,3309162323197), powerIntervalFromScaled (498732142223196449/1000000000000000000:ℚ) (3630005208543,3635250472796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3625117732751,3641876354737), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091)⟩,⟨powerIntervalFromScaled (144821314291409051/250000000000000000:ℚ) (4514651173041,4519769930082), powerIntervalFromScaled (609748117558196449/1000000000000000000:ℚ) (4864583463862,4869580954033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5233186669812,5248613121132), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5402340890826,5417482553396)⟩,⟨powerIntervalFromScaled (103897927158784051/250000000000000000:ℚ) (2783185541568,2788262357107), powerIntervalFromScaled (448941223852096449/1000000000000000000:ℚ) (3114382138183,3119563268290)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (74201371697/102789888000:ℚ) (4882198017725,4898135269237), powerIntervalFromScaled (50149873903/68526592000:ℚ) (5031570537722,5047303944043)⟩,⟨powerIntervalFromScaled (466123078013940109/1000000000000000000:ℚ) (3289508547081,3294724176411), powerIntervalFromScaled (496889149231177007/1000000000000000000:ℚ) (3610482353396,3615727191141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3905311635551,3922038078430)⟩,⟨powerIntervalFromScaled (578649664575240109/1000000000000000000:ℚ) (4507437635591,4512558495914), powerIntervalFromScaled (608729698654477007/1000000000000000000:ℚ) (4852752979669,4857755170287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5402340890826,5417482553396), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5574434438651,5589261701694)⟩,⟨powerIntervalFromScaled (411927302248840109/1000000000000000000:ℚ) (2747511778226,2752574118394), powerIntervalFromScaled (444874861921077007/1000000000000000000:ℚ) (3073377357152,3078548409911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (50149873903/68526592000:ℚ) (5031570537722,5047303944043), powerIntervalFromScaled (19062062503/25697472000:ℚ) (5183401773169,5198907351913)⟩,⟨powerIntervalFromScaled (115967906122404523/250000000000000000:ℚ) (3266390009775,3271601861824), powerIntervalFromScaled (61774838487815071/125000000000000000:ℚ) (3582041798149,3587285745154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3905311635551,3922038078430), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770)⟩,⟨powerIntervalFromScaled (144281630150979523/250000000000000000:ℚ) (4490165726443,4495291555933), powerIntervalFromScaled (75853074764952571/125000000000000000:ℚ) (4830646603352,4835657467022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5574434438651,5589261701694), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5749475704824,5763958457119)⟩,⟨powerIntervalFromScaled (101841628492254523/250000000000000000:ℚ) (2703313633165,2708357122246), powerIntervalFromScaled (54989039726202571/125000000000000000:ℚ) (3023567046129,3028724807559)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (19062062503/25697472000:ℚ) (5183401773169,5198907351913), powerIntervalFromScaled (154543378339/205579776000:ℚ) (5337698378317,5352951752302)⟩,⟨powerIntervalFromScaled (460775940314378621/1000000000000000000:ℚ) (3234686274933,3239892567483), powerIntervalFromScaled (15333282612558589/31250000000000000:ℚ) (3544794873578,3550037166978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566)⟩,⟨powerIntervalFromScaled (574719426587978621/1000000000000000000:ℚ) (4462912564560,4468046042219), powerIntervalFromScaled (9438074343362107/15625000000000000:ℚ) (4798354199237,4803377473101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5749475704824,5763958457119), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5927472986400,5941580620807)⟩,⟨powerIntervalFromScaled (401913053463878621/1000000000000000000:ℚ) (2650760672823,2655780405309), powerIntervalFromScaled (6782150788068357/15625000000000000:ℚ) (2965131454317,2970272130463)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (154543378339/205579776000:ℚ) (5337698378317,5352951752302), powerIntervalFromScaled (26098376109/34263296000:ℚ) (5494466936337,5509443336974)⟩,⟨powerIntervalFromScaled (456840044073284417/1000000000000000000:ℚ) (3194517972855,3199716585022), powerIntervalFromScaled (486292555153562577/1000000000000000000:ℚ) (3498875569335,3504115055878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265)⟩,⟨powerIntervalFromScaled (571432143544184417/1000000000000000000:ℚ) (4425778022968,4430921539973), powerIntervalFromScaled (600370299062662577/1000000000000000000:ℚ) (4755988011458,4761027097148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5927472986400,5941580620807), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6108434488306,6122135906200)⟩,⟨powerIntervalFromScaled (395570787150684417/1000000000000000000:ℚ) (2590051063383,2595041501033), powerIntervalFromScaled (427315094345262577/1000000000000000000:ℚ) (2898278543176,2903397657782)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (26098376109/34263296000:ℚ) (5494466936337,5509443336974), powerIntervalFromScaled (158637134969/205579776000:ℚ) (5653713961010,5668388231615)⟩,⟨powerIntervalFromScaled (45206812030641873/100000000000000000:ℚ) (3146029074864,3151217455896), powerIntervalFromScaled (120271456980377863/250000000000000000:ℚ) (3444440690646,3449675736439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689)⟩,⟨powerIntervalFromScaled (56726860319901873/100000000000000000:ℚ) (4378884776853,4384040336856), powerIntervalFromScaled (148957383481852863/250000000000000000:ℚ) (4703682729162,4708740594080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6108434488306,6122135906200), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6292368325616,6305631941219)⟩,⟨powerIntervalFromScaled (38834374934601873/100000000000000000:ℚ) (2521412272427,2526367142928), powerIntervalFromScaled (104922268181152863/250000000000000000:ℚ) (2823244637751,2828336931574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (158637134969/205579776000:ℚ) (5653713961010,5668388231615), powerIntervalFromScaled (40171003321/51394944000:ℚ) (5815445898349,5829792497388)⟩,⟨powerIntervalFromScaled (223232266067706591/500000000000000000:ℚ) (3089387144364,3094562223910), powerIntervalFromScaled (47504964861563903/100000000000000000:ℚ) (3381670112423,3386898514257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280)⟩,⟨powerIntervalFromScaled (281116460223106591/500000000000000000:ℚ) (4322378435668,4327547556374), powerIntervalFromScaled (59041898144123903/100000000000000000:ℚ) (4641595630696,4646674710658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6292368325616,6305631941219), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6479282525734,6492076270352)⟩,⟨powerIntervalFromScaled (190118077419506591/500000000000000000:ℚ) (2445101969394,2450014166799), powerIntervalFromScaled (41118421215503903/100000000000000000:ℚ) (2740295254190,2745354586085)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (40171003321/51394944000:ℚ) (5815445898349,5829792497388), powerIntervalFromScaled (54243630533/68526592000:ℚ) (5979669128165,5993662132434)⟩,⟨powerIntervalFromScaled (110008458890694511/250000000000000000:ℚ) (3024783700349,3029941800287), powerIntervalFromScaled (468189022145479907/1000000000000000000:ℚ) (3310767136760,3315986035084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192)⟩,⟨powerIntervalFromScaled (139082351871744511/250000000000000000:ℚ) (4256427762308,4261611378329), powerIntervalFromScaled (584143383479379907/1000000000000000000:ℚ) (4569906809999,4575008913280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6479282525734,6492076270352), powerIntervalFromScaled (28501138849/34263296000:ℚ) (6669185030498,6681476356668)⟩,⟨powerIntervalFromScaled (92813103284844511/250000000000000000:ℚ) (2361409151453,2366270638614), powerIntervalFromScaled (401805359406979907/1000000000000000000:ℚ) (2649726126022,2654745376029)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (54243630533/68526592000:ℚ) (5979669128165,5993662132434), powerIntervalFromScaled (82388884957/102789888000:ℚ) (6146389965578,6160003073317)⟩,⟨powerIntervalFromScaled (216390397876554619/500000000000000000:ℚ) (2952434702033,2957571449961), powerIntervalFromScaled (115127297729115939/250000000000000000:ℚ) (3231958961972,3237164755641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258)⟩,⟨powerIntervalFromScaled (274781294979504619/500000000000000000:ℚ) (4181224983859,4186423350925), powerIntervalFromScaled (144251931012790939/250000000000000000:ℚ) (4488819490027,4493945702861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28501138849/34263296000:ℚ) (6669185030498,6681476356668), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6862083698202,6873839583755)⟩,⟨powerIntervalFromScaled (180698572354654619/500000000000000000:ℚ) (2270655529583,2275457242893), powerIntervalFromScaled (97889400170790939/250000000000000000:ℚ) (2551864458486,2556835433167)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (82388884957/102789888000:ℚ) (6146389965578,6160003073317), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6487349408918,6500122319285)⟩,⟨powerIntervalFromScaled (25473768337080551/62500000000000000:ℚ) (2705380324439,2710424717819), powerIntervalFromScaled (459636677977115623/1000000000000000000:ℚ) (3223043209339,3228247349234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (32825669410674301/62500000000000000:ℚ) (3914100834195,3919335771665), powerIntervalFromScaled (576638272288215623/1000000000000000000:ℚ) (4484633566145,4489760967256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6862083698202,6873839583755), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315)⟩,⟨powerIntervalFromScaled (20677754030643051/62500000000000000:ℚ) (1996518220556,2001107058079), powerIntervalFromScaled (388067304714715623/1000000000000000000:ℚ) (2518798235771,2523751699531)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6487349408918,6500122319285), powerIntervalFromScaled (44264759951/51394944000:ℚ) (7199510602262,7210271171652)⟩,⟨powerIntervalFromScaled (176251460586273787/500000000000000000:ℚ) (2189715571641,2194459616651), powerIntervalFromScaled (450589422960573797/1000000000000000000:ℚ) (3131050859557,3136235865624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716)⟩,⟨powerIntervalFromScaled (235664475583073787/500000000000000000:ℚ) (3343159115268,3348382620983), powerIntervalFromScaled (568472813584273797/1000000000000000000:ℚ) (4392431493952,4397583648068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8082825141926,8090648825398)⟩,⟨powerIntervalFromScaled (132232577898973787/500000000000000000:ℚ) (1440820126519,1444803115892), powerIntervalFromScaled (373634308898173797/1000000000000000000:ℚ) (2383509861676,2388385144778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (44264759951/51394944000:ℚ) (7199510602262,7210271171652), powerIntervalFromScaled (23155819133/25697472000:ℚ) (7952312604108,7960598974062)⟩,⟨powerIntervalFromScaled (37848204475873919/125000000000000000:ℚ) (1754731746220,1759088393041), powerIntervalFromScaled (49514246499182871/125000000000000000:ℚ) (2595233266434,2600226283234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564)⟩,⟨powerIntervalFromScaled (52765858769598919/125000000000000000:ℚ) (2847163471055,2852264619723), powerIntervalFromScaled (64407114853132871/125000000000000000:ℚ) (3806517801144,3811760225773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8082825141926,8090648825398), powerIntervalFromScaled (814772927/856582400:ℚ) (8957532137383,8962015703259)⟩,⟨powerIntervalFromScaled (25330495360911419/125000000000000000:ℚ) (977628158038,980872617533), powerIntervalFromScaled (38472814753382871/125000000000000000:ℚ) (1797071621159,1801472186381)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (23155819133/25697472000:ℚ) (7952312604108,7960598974062), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (78752087632117907/500000000000000000:ℚ) (677265214413,679868360332), powerIntervalFromScaled (166229369794712769/500000000000000000:ℚ) (2010727264872,2015328395702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (226088460585012769/500000000000000000:ℚ) (3147132039589,3152320665123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8957532137383,8962015703259), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (15154947201967907/500000000000000000:ℚ) (61410690042,61857950239), powerIntervalFromScaled (115968393130962769/500000000000000000:ℚ) (1190101713691,1193716749400)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13324931907381,13342408862157)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (111859831936726213/500000000000000000:ℚ) (1129185824739,1132700622358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1988933449213/5000000000000:ℚ) (2611212048952,2616212925551)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13324931907381,13342408862157), powerIntervalFromScaled (31343332393/25697472000:ℚ) (15448913423355,15479626836295)⟩,⟨powerIntervalFromScaled (73184306282678621/1000000000000000000:ℚ) (221762111893,222968907636), powerIntervalFromScaled (366858358164415623/1000000000000000000:ℚ) (2320808189311,2325643561513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561), powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268702699484615623/1000000000000000000:ℚ) (1474570870403,1478598375722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17716821103933,17763149935992)⟩,⟨powerIntervalFromScaled (263242344108678621/1000000000000000000:ℚ) (1431126453442,1435096449856), powerIntervalFromScaled (595210668134115623/1000000000000000000:ℚ) (4696568038514,4701628394021)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (31343332393/25697472000:ℚ) (15448913423355,15479626836295), powerIntervalFromScaled (64733543101/51394944000:ℚ) (16575157672817,16613447300571)⟩,⟨powerIntervalFromScaled (46545764945938619/200000000000000000:ℚ) (1196026129708,1199650672941), powerIntervalFromScaled (50415061466477571/125000000000000000:ℚ) (2664292648055,2669318638496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990)⟩,⟨powerIntervalFromScaled (27039766772798619/200000000000000000:ℚ) (542196786346,544453317306), powerIntervalFromScaled (38912152396715071/125000000000000000:ℚ) (1827041493423,1831472283788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17716821103933,17763149935992), powerIntervalFromScaled (11493911459/8565824000:ℚ) (19039702323203,19095768503668)⟩,⟨powerIntervalFromScaled (91903918557498619/200000000000000000:ℚ) (3221847364805,3227051280213), powerIntervalFromScaled (81444076505190071/125000000000000000:ℚ) (5357903896483,5362670047183)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (64733543101/51394944000:ℚ) (16575157672817,16613447300571), powerIntervalFromScaled (131513964517/102789888000:ℚ) (17154459331471,17196784518033)⟩,⟨powerIntervalFromScaled (315264594634718721/1000000000000000000:ℚ) (1861057395646,1865521642645), powerIntervalFromScaled (102258660726387687/250000000000000000:ℚ) (2719453235459,2724503726811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16273966899157,16310194938490)⟩,⟨powerIntervalFromScaled (223859010143618721/1000000000000000000:ℚ) (1130210449682,1133726971431), powerIntervalFromScaled (80093921237812687/250000000000000000:ℚ) (1905168155565,1909674469802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (19039702323203,19095768503668), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19720592567207,19781837365520)⟩,⟨powerIntervalFromScaled (561719059673318721/1000000000000000000:ℚ) (4316625256451,4321795699040), powerIntervalFromScaled (166884981913562687/250000000000000000:ℚ) (5550471431668,5555129376624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (131513964517/102789888000:ℚ) (17154459331471,17196784518033), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072)⟩,⟨powerIntervalFromScaled (85155264169791113/250000000000000000:ℚ) (2083036263574,2087697756746), powerIntervalFromScaled (8769605941337247/20000000000000000:ℚ) (3009241002258,3014394725218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16273966899157,16310194938490), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (63142953361941113/250000000000000000:ℚ) (1347414656674,1351268482415), powerIntervalFromScaled (7067717622057247/20000000000000000:ℚ) (2197709508808,2202459436699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19720592567207,19781837365520), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (149308595063191113/250000000000000000:ℚ) (4719845841985,4724897991865), powerIntervalFromScaled (14149639622835247/20000000000000000:ℚ) (6040769585364,6045109804556)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586)⟩ ![
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072), powerIntervalFromScaled (269168563979/205579776000:ℚ) (18043727030508,18092421120564)⟩,⟨powerIntervalFromScaled (191202888025209183/500000000000000000:ℚ) (2465450772633,2470374676880), powerIntervalFromScaled (436124320875696209/1000000000000000000:ℚ) (2985718108540,2990864989400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17217285607863,17260053919833)⟩,⟨powerIntervalFromScaled (148955175991509183/500000000000000000:ℚ) (1713728544362,1718041270548), powerIntervalFromScaled (352887600802596209/1000000000000000000:ℚ) (2193197171967,2197943784255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20766351621867,20835759538883)⟩,⟨powerIntervalFromScaled (324698477572309183/500000000000000000:ℚ) (5332102496922,5336882404548), powerIntervalFromScaled (710458162707596209/1000000000000000000:ℚ) (6077820546142,6082134392416)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (269168563979/205579776000:ℚ) (18043727030508,18092421120564), powerIntervalFromScaled (135607721147/102789888000:ℚ) (18345582874436,18396485180250)⟩,⟨powerIntervalFromScaled (197229198267047831/500000000000000000:ℚ) (2579448547406,2584433662158), powerIntervalFromScaled (89868107880900161/200000000000000000:ℚ) (3118417972954,3123600053150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17217285607863,17260053919833), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846)⟩,⟨powerIntervalFromScaled (155907127134797831/500000000000000000:ℚ) (1831463347086,1835898537328), powerIntervalFromScaled (73602395432820161/200000000000000000:ℚ) (2331446221693,2336288533588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20766351621867,20835759538883), powerIntervalFromScaled (1417836293/1007744000:ℚ) (21121470486911,21193706190036)⟩,⟨powerIntervalFromScaled (333360427834997831/500000000000000000:ℚ) (5540553992211,5545217745138), powerIntervalFromScaled (145812528076620161/200000000000000000:ℚ) (6311032102948,6315172643951)⟩⟩])

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165)⟩ ![
    ⟨⟨powerIntervalFromScaled (135607721147/102789888000:ℚ) (18345582874436,18396485180250), powerIntervalFromScaled (91087440203/68526592000:ℚ) (18650161905561,18703315504256)⟩,⟨powerIntervalFromScaled (81229340261908423/200000000000000000:ℚ) (2691530693760,2696568984035), powerIntervalFromScaled (462196742516242527/1000000000000000000:ℚ) (3249225056934,3254433953689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17862239822076,17909617404731)⟩,⟨powerIntervalFromScaled (65080717920908423/200000000000000000:ℚ) (1948875689767,1953422249749), powerIntervalFromScaled (382826932563742527/1000000000000000000:ℚ) (2469406908042,2474333060424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (21121470486911,21193706190036), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21479863656200,21554981081123)⟩,⟨powerIntervalFromScaled (136747092511408423/200000000000000000:ℚ) (5747706012603,5752243267316), powerIntervalFromScaled (747363300202942527/1000000000000000000:ℚ) (6543102389999,6547058290050)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165), powerIntervalFromScaled (71/128:ℚ) (2734679493156,2750843923110)⟩ ![
    ⟨⟨powerIntervalFromScaled (91087440203/68526592000:ℚ) (18650161905561,18703315504256), powerIntervalFromScaled (548571519533/411159552000:ℚ) (18803473833821,18857769317265)⟩,⟨powerIntervalFromScaled (42711627219090841/100000000000000000:ℚ) (2896314472596,2901432920756), powerIntervalFromScaled (4591748397253357/10000000000000000:ℚ) (3218327052266,3223530303157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17862239822076,17909617404731), powerIntervalFromScaled (269044330153/205579776000:ℚ) (18025493674696,18074055119286)⟩,⟨powerIntervalFromScaled (34832406384240841/100000000000000000:ℚ) (2152006181355,2156721911627), powerIntervalFromScaled (3808034199274357/10000000000000000:ℚ) (2450417223734,2455332502267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21479863656200,21554981081123), powerIntervalFromScaled (97528261987/68526592000:ℚ) (21660289600871,21736868217295)⟩,⟨powerIntervalFromScaled (71008644725480841/100000000000000000:ℚ) (6073189120854,6077506281410), powerIntervalFromScaled (7470847297283357/10000000000000000:ℚ) (6539550196308,6543509011969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2734679493156,2750843923110), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (548571519533/411159552000:ℚ) (18803473833821,18857769317265), powerIntervalFromScaled (68827299731/51394944000:ℚ) (18957468016923,19012916255496)⟩,⟨powerIntervalFromScaled (432798760635094803/1000000000000000000:ℚ) (2952613222237,2957750025935), powerIntervalFromScaled (116303638446472759/250000000000000000:ℚ) (3280173422419,3285387554470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (18025493674696,18074055119286), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837)⟩,⟨powerIntervalFromScaled (355000744722594803/1000000000000000000:ℚ) (2212353383529,2217113980671), powerIntervalFromScaled (96963555479997759/250000000000000000:ℚ) (2516783923374,2521736300496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528261987/68526592000:ℚ) (21660289600871,21736868217295), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21841535913014,21919589330312)⟩,⟨powerIntervalFromScaled (718480337340094803/1000000000000000000:ℚ) (6178042746235,6182283648200), powerIntervalFromScaled (188970465316872759/250000000000000000:ℚ) (6652018255066,6655883432299)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (73/128:ℚ) (2907022271543,2923393184547)⟩ ![
    ⟨⟨powerIntervalFromScaled (68827299731/51394944000:ℚ) (18957468016923,19012916255496), powerIntervalFromScaled (184221758721/137053184000:ℚ) (19112144937818,19168756835429)⟩,⟨powerIntervalFromScaled (438388675664119357/1000000000000000000:ℚ) (3008325141033,3013478602513), powerIntervalFromScaled (117790532100735317/250000000000000000:ℚ) (3341435661212,3346658933090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18354424205775,18405391536251)⟩,⟨powerIntervalFromScaled (361597366400719357/1000000000000000000:ℚ) (2272488178000,2277291148847), powerIntervalFromScaled (98706399621285317/250000000000000000:ℚ) (2582946947612,2587933825560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21841535913014,21919589330312), powerIntervalFromScaled (98271858029/68526592000:ℚ) (22023603185923,22103145055067)⟩,⟨powerIntervalFromScaled (726795465273219357/1000000000000000000:ℚ) (6282465502887,6286627941192), powerIntervalFromScaled (191150237591685317/250000000000000000:ℚ) (6764079916356,6767849100763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2907022271543,2923393184547), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (184221758721/137053184000:ℚ) (19112144937818,19168756835429), powerIntervalFromScaled (16315063367/12092928000:ℚ) (19267505078007,19325291572011)⟩,⟨powerIntervalFromScaled (221942821799463413/500000000000000000:ℚ) (3063427974857,3068596465295), powerIntervalFromScaled (477017162661467433/1000000000000000000:ℚ) (3402090633154,3407321377140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18354424205775,18405391536251), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18520102151951,18572291594158)⟩,⟨powerIntervalFromScaled (184056785197313413/500000000000000000:ℚ) (2332383788359,2337226708549), powerIntervalFromScaled (401717164876167433/1000000000000000000:ℚ) (2648878992789,2653897847291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (22023603185923,22103145055067), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22206492011069,22287536024525)⟩,⟨powerIntervalFromScaled (367515734204713413/500000000000000000:ℚ) (6386433778522,6390515639361), powerIntervalFromScaled (773241607912867433/1000000000000000000:ℚ) (6875710723184,6879381655781)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (75/128:ℚ) (3085125576842,3101661028552)⟩ ![
    ⟨⟨powerIntervalFromScaled (16315063367/12092928000:ℚ) (19267505078007,19325291572011), powerIntervalFromScaled (556759032793/411159552000:ℚ) (19423548917549,19482520978666)⟩,⟨powerIntervalFromScaled (56161161908989939/125000000000000000:ℚ) (3117899962972,3123081921638), powerIntervalFromScaled (241389630246600169/500000000000000000:ℚ) (3462115685119,3467352306295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18520102151951,18572291594158), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18686589393514,18740013784962)⟩,⟨powerIntervalFromScaled (46818625333289939/125000000000000000:ℚ) (2392014092838,2396894606547), powerIntervalFromScaled (204264270561400169/500000000000000000:ℚ) (2714553380669,2719601760660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22206492011069,22287536024525), powerIntervalFromScaled (99015454071/68526592000:ℚ) (22390202978115,22472762869742)⟩,⟨powerIntervalFromScaled (92898498572264939/125000000000000000:ℚ) (6489924322656,6493923582860), powerIntervalFromScaled (390901724800400169/500000000000000000:ℚ) (6986886575842,6990457092461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3085125576842,3101661028552), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (556759032793/411159552000:ℚ) (19423548917549,19482520978666), powerIntervalFromScaled (46567159259/34263296000:ℚ) (19580276935070,19640445567303)⟩,⟨powerIntervalFromScaled (454599265915213803/1000000000000000000:ℚ) (3171719825809,3176913759211), powerIntervalFromScaled (244224015277702251/500000000000000000:ℚ) (3521488634747,3526729610159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18686589393514,18740013784962), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867)⟩,⟨powerIntervalFromScaled (380903313511713803/1000000000000000000:ℚ) (2451353597784,2456269417406), powerIntervalFromScaled (207629675955902251/500000000000000000:ℚ) (2779944034239,2785019561518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (22390202978115,22472762869742), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22574736674925,22658826219870)⟩,⟨powerIntervalFromScaled (751264671971813803/1000000000000000000:ℚ) (6592914238631,6596828965023), powerIntervalFromScaled (395143047906052251/500000000000000000:ℚ) (7097583724183,7101051754868)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058)⟩ ![
    ⟨⟨powerIntervalFromScaled (46567159259/34263296000:ℚ) (19580276935070,19640445567303), powerIntervalFromScaled (560852789423/411159552000:ℚ) (19737689607770,19799065848330)⟩,⟨powerIntervalFromScaled (229907597525795199/500000000000000000:ℚ) (3224866753503,3230071234501), powerIntervalFromScaled (19760923444559339/40000000000000000:ℚ) (3580187759565,3585431637358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867), powerIntervalFromScaled (275736694531/205579776000:ℚ) (19021994275153,19077927251882)⟩,⟨powerIntervalFromScaled (193588078725795199/500000000000000000:ℚ) (2510377413081,2515326318866), powerIntervalFromScaled (16876369058767339/40000000000000000:ℚ) (2845025455214,2850125824072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22574736674925,22658826219870), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22760093687578,22845726702175)⟩,⟨powerIntervalFromScaled (379630584518545199/500000000000000000:ℚ) (6695380976000,6699209324739), powerIntervalFromScaled (31947566859939339/40000000000000000:ℚ) (7207778760274,7211142328658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (560852789423/411159552000:ℚ) (19737689607770,19799065848330), powerIntervalFromScaled (281449833869/205579776000:ℚ) (19895787411440,19958382330659)⟩,⟨powerIntervalFromScaled (464936726390995751/1000000000000000000:ℚ) (3277320395153,3282534062053), powerIntervalFromScaled (499504044930646993/1000000000000000000:ℚ) (3638191786762,3643437185295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (19021994275153,19077927251882), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847)⟩,⟨powerIntervalFromScaled (393367193129295751/1000000000000000000:ℚ) (2569061229400,2574041069043), powerIntervalFromScaled (428477798449446993/1000000000000000000:ℚ) (2909772703172,2914895679972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22760093687578,22845726702175), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22946274600380,23033464942050)⟩,⟨powerIntervalFromScaled (767177134371795751/1000000000000000000:ℚ) (6797302323307,6801042539218), powerIntervalFromScaled (807012306069746993/1000000000000000000:ℚ) (7317448611403,7320705834077)⟩⟩])

private theorem secondRRLLRRLChecked : secondRRLLRRL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545)⟩ ![
    ⟨⟨powerIntervalFromScaled (281449833869/205579776000:ℚ) (19895787411440,19958382330659), powerIntervalFromScaled (188315515351/137053184000:ℚ) (20054570820463,20118395521721)⟩,⟨powerIntervalFromScaled (93992701546059779/200000000000000000:ℚ) (3329060848747,3334282404371), powerIntervalFromScaled (504890529154686741/1000000000000000000:ℚ) (3695479883582,3700725490520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19360643854757,19419137288441)⟩,⟨powerIntervalFromScaled (79895216642019779/200000000000000000:ℚ) (2627381297057,2632389985250), powerIntervalFromScaled (434964705826686741/1000000000000000000:ℚ) (2974161376109,2979304798827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22946274600380,23033464942050), powerIntervalFromScaled (20100529231/13705318400:ℚ) (23133279995876,23222041563026)⟩,⟨powerIntervalFromScaled (155002445324859779/200000000000000000:ℚ) (6898656401190,6902306817085), powerIntervalFromScaled (815255133285186741/1000000000000000000:ℚ) (7426570533407,7429719619271)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545), powerIntervalFromScaled (159/256:ℚ) (3507080622876,3523823749337)⟩ ![
    ⟨⟨powerIntervalFromScaled (188315515351/137053184000:ℚ) (20054570820463,20118395521721), powerIntervalFromScaled (1131939970421/822319104000:ℚ) (20134219774845,20198663541194)⟩,⟨powerIntervalFromScaled (480389001657315847/1000000000000000000:ℚ) (3437175892585,3442410253420), powerIntervalFromScaled (2510689632950559/5000000000000000:ℚ) (3666169449605,3671415109258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19360643854757,19419137288441), powerIntervalFromScaled (557050359377/411159552000:ℚ) (19445813817011,19504955510413)⟩,⟨powerIntervalFromScaled (410996305086715847/1000000000000000000:ℚ) (2738471336254,2743529903547), powerIntervalFromScaled (2163835617560059/5000000000000000:ℚ) (2952298840828,2957435546301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (23133279995876,23222041563026), powerIntervalFromScaled (201377090331/137053184000:ℚ) (23227092056200,23316644460773)⟩,⟨powerIntervalFromScaled (788259919198615847/1000000000000000000:ℚ) (7071092889595,7074585671258), powerIntervalFromScaled (4069680092740059/5000000000000000:ℚ) (7409073541262,7412240120685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (159/256:ℚ) (3507080622876,3523823749337), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1131939970421/822319104000:ℚ) (20134219774845,20198663541194), powerIntervalFromScaled (35437089023/25697472000:ℚ) (20214040307828,20279105927469)⟩,⟨powerIntervalFromScaled (241430043147079513/500000000000000000:ℚ) (3462960003326,3468196696534), powerIntervalFromScaled (126182654496449089/250000000000000000:ℚ) (3693775106584,3699020725687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (557050359377/411159552000:ℚ) (19445813817011,19504955510413), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203)⟩,⟨powerIntervalFromScaled (207009745255379513/500000000000000000:ℚ) (2767862000935,2772932678978), powerIntervalFromScaled (108979510889799089/250000000000000000:ℚ) (2983661320051,2988807590126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201377090331/137053184000:ℚ) (23227092056200,23316644460773), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23321110454860,23411457186781)⟩,⟨powerIntervalFromScaled (396073657214829513/500000000000000000:ℚ) (7121945194529,7125390339497), powerIntervalFromScaled (204491435979249089/250000000000000000:ℚ) (7462565172535,7465678086450)⟩⟩]))

private theorem secondRRLLRRRChecked : secondRRLLRRR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split secondRRLLRRL secondRRLLRRR

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLLRRLChecked secondRRLLRRRChecked

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (161/256:ℚ) (3604864985788,3621622206852)⟩ ![
    ⟨⟨powerIntervalFromScaled (35437089023/25697472000:ℚ) (20214040307828,20279105927469), powerIntervalFromScaled (378677909017/274106368000:ℚ) (20294032478318,20359722743562)⟩,⟨powerIntervalFromScaled (121326829034576703/250000000000000000:ℚ) (3488554658207,3493793396072), powerIntervalFromScaled (253649726425197427/500000000000000000:ℚ) (3721190686932,3726435974810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203), powerIntervalFromScaled (559281147503/411159552000:ℚ) (19616763364312,19677211389420)⟩,⟨powerIntervalFromScaled (104255495366801703/250000000000000000:ℚ) (2797148634813,2802230938212), powerIntervalFromScaled (219524158718097427/500000000000000000:ℚ) (3014920968615,3020076304345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23321110454860,23411457186781), powerIntervalFromScaled (202120686373/137053184000:ℚ) (23415335264184,23506479818474)⟩,⟨powerIntervalFromScaled (199003582710376703/250000000000000000:ℚ) (7172644101836,7176041239243), powerIntervalFromScaled (410987580170797427/500000000000000000:ℚ) (7515906777003,7518965632411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (161/256:ℚ) (3604864985788,3621622206852), powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346)⟩ ![
    ⟨⟨powerIntervalFromScaled (378677909017/274106368000:ℚ) (20294032478318,20359722743562), powerIntervalFromScaled (569040302683/411159552000:ℚ) (20374196345137,20440514052396)⟩,⟨powerIntervalFromScaled (243865324250244463/500000000000000000:ℚ) (3513957519130,3519198021733), powerIntervalFromScaled (127461096414318257/250000000000000000:ℚ) (3748413757156,3753658431350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559281147503/411159552000:ℚ) (19616763364312,19677211389420), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19702543103708,19763649211544)⟩,⟨powerIntervalFromScaled (210001868549944463/500000000000000000:ℚ) (2826328459878,2831421911512), powerIntervalFromScaled (110539475393018257/250000000000000000:ℚ) (3046074931261,3051238842366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (202120686373/137053184000:ℚ) (23415335264184,23506479818474), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23509766556391,23601712433161)⟩,⟨powerIntervalFromScaled (399930463543544463/500000000000000000:ℚ) (7223186986945,7226535756734), powerIntervalFromScaled (206491055933443257/250000000000000000:ℚ) (7569095639884,7572100055001)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346), powerIntervalFromScaled (163/256:ℚ) (3704117937717,3720877134558)⟩ ![
    ⟨⟨powerIntervalFromScaled (569040302683/411159552000:ℚ) (20374196345137,20440514052396), powerIntervalFromScaled (1140127483681/822319104000:ℚ) (20454531967020,20521479916807)⟩,⟨powerIntervalFromScaled (245065020463364449/500000000000000000:ℚ) (3539166273874,3544408269026), powerIntervalFromScaled (512365371129224853/1000000000000000000:ℚ) (3775441909443,3780685695650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19702543103708,19763649211544), powerIntervalFromScaled (561511935629/411159552000:ℚ) (19788526256291,19850293731919)⟩,⟨powerIntervalFromScaled (211482358391914449/500000000000000000:ℚ) (2855398728626,2860502859611), powerIntervalFromScaled (445246752640424853/1000000000000000000:ℚ) (3077120382745,3082292387575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23509766556391,23601712433161), powerIntervalFromScaled (40572856483/27410636800:ℚ) (23604404403594,23697155108037)⟩,⟨powerIntervalFromScaled (401843531026064449/500000000000000000:ℚ) (7273571244545,7276871297422), powerIntervalFromScaled (829932890252224853/1000000000000000000:ℚ) (7622129065577,7625078669788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (163/256:ℚ) (3704117937717,3720877134558), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (1140127483681/822319104000:ℚ) (20454531967020,20521479916807), powerIntervalFromScaled (95181196833/68526592000:ℚ) (20535039402617,20602620399538)⟩,⟨powerIntervalFromScaled (492505451195337611/1000000000000000000:ℚ) (3564178635847,3569421859031), powerIntervalFromScaled (514862364235391627/1000000000000000000:ℚ) (3802272761434,3807515393441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561511935629/411159552000:ℚ) (19788526256291,19850293731919), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763)⟩,⟨powerIntervalFromScaled (425904880122437611/1000000000000000000:ℚ) (2884356723584,2889471073237), powerIntervalFromScaled (448314827557891627/1000000000000000000:ℚ) (3108054527398,3113234152893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40572856483/27410636800:ℚ) (23604404403594,23697155108037), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23699248877799,23792807920184)⟩,⟨powerIntervalFromScaled (807492694852737611/1000000000000000000:ℚ) (7323794288413,7327045285802), powerIntervalFromScaled (833881116299991627/1000000000000000000:ℚ) (7675004377497,7677898811314)⟩⟩]))

private theorem secondRRLRLLLChecked : secondRRLRLLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (165/256:ℚ) (3804843109410,3821591952991)⟩ ![
    ⟨⟨powerIntervalFromScaled (95181196833/68526592000:ℚ) (20535039402617,20602620399538), powerIntervalFromScaled (67307131783/48371712000:ℚ) (20615718710493,20683935563242)⟩,⟨powerIntervalFromScaled (494856837314857921/1000000000000000000:ℚ) (3588992343871,3594236538174), powerIntervalFromScaled (258667660094371373/500000000000000000:ℚ) (3828903955996,3834145175620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763), powerIntervalFromScaled (112748544751/82231910400:ℚ) (19961103108347,20024203196160)⟩,⟨powerIntervalFromScaled (428824186945657921/1000000000000000000:ℚ) (2913199756865,2918323872665), powerIntervalFromScaled (225681041740271373/500000000000000000:ℚ) (3138874598674,3144061380333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23699248877799,23792807920184), powerIntervalFromScaled (203607878457/137053184000:ℚ) (23794300050904,23888670946571)⟩,⟨powerIntervalFromScaled (811277784833057921/1000000000000000000:ℚ) (7373853551247,7377055165246), powerIntervalFromScaled (418904429260821373/500000000000000000:ℚ) (7727718917914,7730557832928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (165/256:ℚ) (3804843109410,3821591952991), powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876)⟩ ![
    ⟨⟨powerIntervalFromScaled (67307131783/48371712000:ℚ) (20615718710493,20683935563242), powerIntervalFromScaled (573134059313/411159552000:ℚ) (20696569949126,20765425470484)⟩,⟨powerIntervalFromScaled (124296039380198589/250000000000000000:ℚ) (3613605161948,3618850078001), powerIntervalFromScaled (51978419444334371/100000000000000000:ℚ) (3855333161011,3860572718036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112748544751/82231910400:ℚ) (19961103108347,20024203196160), powerIntervalFromScaled (282429058909/205579776000:ℚ) (20047696961174,20111468304066)⟩,⟨powerIntervalFromScaled (107930649326548589/250000000000000000:ℚ) (2941925169714,2947058607265), powerIntervalFromScaled (45438847780154371/100000000000000000:ℚ) (3169577858736,3174771340575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203607878457/137053184000:ℚ) (23794300050904,23888670946571), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23889557994702,23984744264054)⟩,⟨powerIntervalFromScaled (203760572890473589/250000000000000000:ℚ) (7423746484495,7426898397828), powerIntervalFromScaled (84171607380034371/100000000000000000:ℚ) (7780270047780,7783053106624)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876), powerIntervalFromScaled (167/256:ℚ) (3907044096145,3923770048855)⟩ ![
    ⟨⟨powerIntervalFromScaled (573134059313/411159552000:ℚ) (20696569949126,20765425470484), powerIntervalFromScaled (382771665647/274106368000:ℚ) (20777593176912,20847090183739)⟩,⟨powerIntervalFromScaled (99897474054654101/200000000000000000:ℚ) (3638014879053,3643260274963), powerIntervalFromScaled (522208942691449667/1000000000000000000:ℚ) (3881558069163,3886795721275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (20047696961174,20111468304066), powerIntervalFromScaled (565973511881/411159552000:ℚ) (20134494533900,20198940438305)⟩,⟨powerIntervalFromScaled (86920014295614101/200000000000000000:ℚ) (2970530332092,2975672655083), powerIntervalFromScaled (457393968148049667/1000000000000000000:ℚ) (3200161598038,3205361332552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23889557994702,23984744264054), powerIntervalFromScaled (204351474499/137053184000:ℚ) (23985022780877,24081027949379)⟩,⟨powerIntervalFromScaled (163757234966174101/200000000000000000:ℚ) (7473470558200,7476572464173), powerIntervalFromScaled (845602719255449667/1000000000000000000:ℚ) (7832655146586,7835382022883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (167/256:ℚ) (3907044096145,3923770048855), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (382771665647/274106368000:ℚ) (20777593176912,20847090183739), powerIntervalFromScaled (143795234407/102789888000:ℚ) (20858788452161,20928929765391)⟩,⟨powerIntervalFromScaled (250883217127411281/500000000000000000:ℚ) (3662219308925,3667464950209), powerIntervalFromScaled (104921904172184899/200000000000000000:ℚ) (3907576397736,3912811910458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (565973511881/411159552000:ℚ) (20134494533900,20198940438305), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574)⟩,⟨powerIntervalFromScaled (218728284976811281/500000000000000000:ℚ) (2999012642261,3004163422424), powerIntervalFromScaled (92075702475844899/200000000000000000:ℚ) (3230623134937,3235828683059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (204351474499/137053184000:ℚ) (23985022780877,24081027949379), powerIntervalFromScaled (5118081813/3426329600:ℚ) (24080694481011,24177522079178)⟩,⟨powerIntervalFromScaled (411254697325661281/500000000000000000:ℚ) (7523023260836,7526074863289), powerIntervalFromScaled (169893750447924899/200000000000000000:ℚ) (7884871612196,7887541990518)⟩⟩]))

private theorem secondRRLRLLRChecked : secondRRLRLLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLRLL : SmallRowFastTree := .split secondRRLRLLL secondRRLRLLR

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLLChecked secondRRLRLLRChecked

private def secondRRLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (169/256:ℚ) (4010724458504,4027414775766)⟩ ![
    ⟨⟨powerIntervalFromScaled (143795234407/102789888000:ℚ) (20858788452161,20928929765391), powerIntervalFromScaled (1152408753571/822319104000:ℚ) (20940155833100,21010944277737)⟩,⟨powerIntervalFromScaled (252010654183871973/500000000000000000:ℚ) (3686216289862,3691461949388), powerIntervalFromScaled (52698588511248327/100000000000000000:ℚ) (3933385888413,3938619035045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574), powerIntervalFromScaled (568204300007/411159552000:ℚ) (20308701144411,20374506112440)⟩,⟨powerIntervalFromScaled (220146026720621973/500000000000000000:ℚ) (3027369526384,3032528343456), powerIntervalFromScaled (46334206858278327/100000000000000000:ℚ) (3260959815294,3266170746359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (24080694481011,24177522079178), powerIntervalFromScaled (205095070541/137053184000:ℚ) (24176573166578,24274226729971)⟩,⟨powerIntervalFromScaled (413105955626371973/500000000000000000:ℚ) (7572402099166,7575403112426), powerIntervalFromScaled (85331413033588327/100000000000000000:ℚ) (7936916860693,7939530436516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (169/256:ℚ) (4010724458504,4027414775766), powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997)⟩ ![
    ⟨⟨powerIntervalFromScaled (1152408753571/822319104000:ℚ) (20940155833100,21010944277737), powerIntervalFromScaled (192409271981/137053184000:ℚ) (21021695377871,21093133782984)⟩,⟨powerIntervalFromScaled (506251951731453307/1000000000000000000:ℚ) (3710003684528,3715249142442), powerIntervalFromScaled (66167248979670303/125000000000000000:ℚ) (3958984307089,3964214868637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (568204300007/411159552000:ℚ) (20308701144411,20374506112440), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20396110334573,20462599815343)⟩,⟨powerIntervalFromScaled (443106482862553307/1000000000000000000:ℚ) (3055598438135,3060764879813), powerIntervalFromScaled (58285574384157803/125000000000000000:ℚ) (3291169012117,3296384903815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (205095070541/137053184000:ℚ) (24176573166578,24274226729971), powerIntervalFromScaled (6043143193/4030976000:ℚ) (24272658908948,24371141978169)⟩,⟨powerIntervalFromScaled (829893685079253307/1000000000000000000:ℚ) (7621604598077,7624554746912), powerIntervalFromScaled (107142351419482803/125000000000000000:ℚ) (7988788326248,7991344805903)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997), powerIntervalFromScaled (171/256:ℚ) (4115887723113,4132529454961)⟩ ![
    ⟨⟨powerIntervalFromScaled (192409271981/137053184000:ℚ) (21021695377871,21093133782984), powerIntervalFromScaled (1156502510201/822319104000:ℚ) (21103407144534,21175498343253)⟩,⟨powerIntervalFromScaled (508458323680602991/1000000000000000000:ℚ) (3733579379764,3738824423427), powerIntervalFromScaled (531665797655013289/1000000000000000000:ℚ) (3984369443687,3989597208802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20396110334573,20462599815343), powerIntervalFromScaled (570435088133/411159552000:ℚ) (20483723549389,20550900870595)⟩,⟨powerIntervalFromScaled (445899819350802991/1000000000000000000:ℚ) (3083696858334,3088870520235), powerIntervalFromScaled (469206050389213289/1000000000000000000:ℚ) (3321248125190,3326468563529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (24272658908948,24371141978169), powerIntervalFromScaled (205838666583/137053184000:ℚ) (24368951779387,24468267900072)⟩,⟨powerIntervalFromScaled (833554676788302991/1000000000000000000:ℚ) (7670628300446,7673527320016), powerIntervalFromScaled (860942753336913289/1000000000000000000:ℚ) (8040483460962,8042982561594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (171/256:ℚ) (4115887723113,4132529454961), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156502510201/822319104000:ℚ) (21103407144534,21175498343253), powerIntervalFromScaled (289637347129/205579776000:ℚ) (21185291191063,21258038020575)⟩,⟨powerIntervalFromScaled (510640383762108739/1000000000000000000:ℚ) (3756941286398,3762185710318), powerIntervalFromScaled (533969259409770103/1000000000000000000:ℚ) (4009539111969,4014763876879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (570435088133/411159552000:ℚ) (20483723549389,20550900870595), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378)⟩,⟨powerIntervalFromScaled (448672024247608739/1000000000000000000:ℚ) (3111662294573,3116842780189), powerIntervalFromScaled (472106393290070103/1000000000000000000:ℚ) (3351194580721,3356419159983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (205838666583/137053184000:ℚ) (24368951779387,24468267900072), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24465451849054,24565604571867)⟩,⟨powerIntervalFromScaled (837194847247408739/1000000000000000000:ℚ) (7719470766985,7722318402795), powerIntervalFromScaled (864725914538970103/1000000000000000000:ℚ) (8091999734724,8094441184240)⟩⟩]))

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (173/256:ℚ) (4222537383368,4239117375990)⟩ ![
    ⟨⟨powerIntervalFromScaled (289637347129/205579776000:ℚ) (21185291191063,21258038020575), powerIntervalFromScaled (386865422277/274106368000:ℚ) (21267347575351,21340752876892)⟩,⟨powerIntervalFromScaled (51279809173328369/100000000000000000:ℚ) (3780087339074,3785330944839), powerIntervalFromScaled (536248334169032937/1000000000000000000:ℚ) (4034491149368,4039712717810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378), powerIntervalFromScaled (572665876259/411159552000:ℚ) (20659562356408,20728125362751)⟩,⟨powerIntervalFromScaled (45142305910148369/100000000000000000:ℚ) (3139492280874,3144679201531), powerIntervalFromScaled (474985582754932937/1000000000000000000:ℚ) (3381005831013,3386234153712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24465451849054,24565604571867), powerIntervalFromScaled (1652658101/1096425472:ℚ) (24562159189006,24663152069634)⟩,⟨powerIntervalFromScaled (84081415753238369/100000000000000000:ℚ) (7768129576106,7770925583962), powerIntervalFromScaled (868488253443232937/1000000000000000000:ℚ) (8143334635081,8145718172109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (173/256:ℚ) (4222537383368,4239117375990), powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677)⟩ ![
    ⟨⟨powerIntervalFromScaled (386865422277/274106368000:ℚ) (21267347575351,21340752876892), powerIntervalFromScaled (581321572573/411159552000:ℚ) (21349576355209,21423642974063)⟩,⟨powerIntervalFromScaled (514931407559406387/1000000000000000000:ℚ) (3803015496071,3808258092282), powerIntervalFromScaled (67312872402659251/125000000000000000:ℚ) (4059223416823,4064441599977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (572665876259/411159552000:ℚ) (20659562356408,20728125362751), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20747788100024,20817048961645)⟩,⟨powerIntervalFromScaled (454152885665106387/1000000000000000000:ℚ) (3167184377343,3172377352155), powerIntervalFromScaled (59730447247434251/125000000000000000:ℚ) (3410679354132,3415911030966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1652658101/1096425472:ℚ) (24562159189006,24663152069634), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24659073870197,24760910469342)⟩,⟨powerIntervalFromScaled (844412568924906387/1000000000000000000:ℚ) (7816602323785,7819346469738), powerIntervalFromScaled (109028716093646751/125000000000000000:ℚ) (8194485667101,8196811040941)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677), powerIntervalFromScaled (175/256:ℚ) (4330676900127,4347181797384)⟩ ![
    ⟨⟨powerIntervalFromScaled (581321572573/411159552000:ℚ) (21349576355209,21423642974063), powerIntervalFromScaled (1164690023461/822319104000:ℚ) (21431977588362,21506708373854)⟩,⟨powerIntervalFromScaled (64630036426462963/125000000000000000:ℚ) (3825723739146,3830965141346), powerIntervalFromScaled (540733152072331223/1000000000000000000:ℚ) (4083733798597,4088948415023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20747788100024,20817048961645), powerIntervalFromScaled (114979332877/82231910400:ℚ) (20836218171121,20906180236864)⟩,⟨powerIntervalFromScaled (57107683236650463/125000000000000000:ℚ) (3194736169844,3199934825668), powerIntervalFromScaled (480680338373331223/1000000000000000000:ℚ) (3440212653577,3445447303391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24659073870197,24760910469342), powerIntervalFromScaled (207325858667/137053184000:ℚ) (24756195963476,24858879846851)⟩,⟨powerIntervalFromScaled (105998755363812963/125000000000000000:ℚ) (7864886623424,7867578683730), powerIntervalFromScaled (875950299372031223/1000000000000000000:ℚ) (8245450353236,8247717323812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (175/256:ℚ) (4330676900127,4347181797384), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (1164690023461/822319104000:ℚ) (21431977588362,21506708373854), powerIntervalFromScaled (24307018787/17131648000:ℚ) (21514551332457,21589949137949)⟩,⟨powerIntervalFromScaled (519124703664582697/1000000000000000000:ℚ) (3848210073358,3853450103965), powerIntervalFromScaled (542938810444478337/1000000000000000000:ℚ) (4108020202141,4113231077702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114979332877/82231910400:ℚ) (20836218171121,20906180236864), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087)⟩,⟨powerIntervalFromScaled (459548761940482697/1000000000000000000:ℚ) (3222145269679,3227349241069), powerIntervalFromScaled (483495823558278337/1000000000000000000:ℚ) (3469603257987,3474840507722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (207325858667/137053184000:ℚ) (24756195963476,24858879846851), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24853525539588,24957060277912)⟩,⟨powerIntervalFromScaled (851546541175982697/1000000000000000000:ℚ) (7912980105721,7915619866787), powerIntervalFromScaled (879649924440778337/1000000000000000000:ℚ) (8296226233198,8298434571012)⟩⟩]))

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (24307018787/17131648000:ℚ) (21514551332457,21589949137949), powerIntervalFromScaled (585415329203/411159552000:ℚ) (21680216583641,21756957005344)⟩,⟨powerIntervalFromScaled (102989064923322051/200000000000000000:ℚ) (3803165214539,3808407803509), powerIntervalFromScaled (553479080013569573/1000000000000000000:ℚ) (4224699535901,4229889608213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087), powerIntervalFromScaled (289121423287/205579776000:ℚ) (21102735102793,21174820926638)⟩,⟨powerIntervalFromScaled (91195091176342051/200000000000000000:ℚ) (3185715407035,3190912240262), powerIntervalFromScaled (495265472142969573/1000000000000000000:ℚ) (3593310086602,3598554424869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24853525539588,24957060277912), powerIntervalFromScaled (20844125273/13705318400:ℚ) (25048807422791,25154054603151)⟩,⟨powerIntervalFromScaled (169768549065942051/200000000000000000:ℚ) (7876409089877,7879088658115), powerIntervalFromScaled (893188839794269573/1000000000000000000:ℚ) (8482872957608,8484861987014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (585415329203/411159552000:ℚ) (21680216583641,21756957005344), powerIntervalFromScaled (293731103759/205579776000:ℚ) (21846572568284,21924667067976)⟩,⟨powerIntervalFromScaled (103781537797221309/200000000000000000:ℚ) (3845867024750,3851107207031), powerIntervalFromScaled (557802562738592597/1000000000000000000:ℚ) (4272855232591,4278035373287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (21102735102793,21174820926638), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237)⟩,⟨powerIntervalFromScaled (92231908180261309/200000000000000000:ℚ) (3238609567806,3243816572258), powerIntervalFromScaled (500831313664692597/1000000000000000000:ℚ) (3652281925673,3657527493884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (25048807422791,25154054603151), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25244920083728,25351894048902)⟩,⟨powerIntervalFromScaled (171153354580221309/200000000000000000:ℚ) (7970168148913,7972745179563), powerIntervalFromScaled (900525260831192597/1000000000000000000:ℚ) (8584554692494,8586421778915)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (293731103759/205579776000:ℚ) (21846572568284,21924667067976), powerIntervalFromScaled (11559001683/8061952000:ℚ) (22013619744612,22093079816199)⟩,⟨powerIntervalFromScaled (522771363632898087/1000000000000000000:ℚ) (3887648900725,3892886074225), powerIntervalFromScaled (562027344260404853/1000000000000000000:ℚ) (4320076518828,4325246169745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21460956157722,21535920861843)⟩,⟨powerIntervalFromScaled (466257714203098087/1000000000000000000:ℚ) (3290892646957,3296108495069), powerIntervalFromScaled (506311448824804853/1000000000000000000:ℚ) (3710638813027,3715884262573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25244920083728,25351894048902), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25441864084698,25550579217284)⟩,⟨powerIntervalFromScaled (862606115177298087/1000000000000000000:ℚ) (8063121179139,8065595003913), powerIntervalFromScaled (907777284368904853/1000000000000000000:ℚ) (8685439147112,8687183552635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559001683/8061952000:ℚ) (22013619744612,22093079816199), powerIntervalFromScaled (147888991037/102789888000:ℚ) (22181358569557,22262195739002)⟩,⟨powerIntervalFromScaled (2632680208952519/5000000000000000:ℚ) (3928496092228,3933729705708), powerIntervalFromScaled (566153095459528529/1000000000000000000:ℚ) (4366347626583,4371506285463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21460956157722,21535920861843), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445)⟩,⟨powerIntervalFromScaled (2356348415507519/5000000000000000:ℚ) (3342546782112,3347770204892), powerIntervalFromScaled (511705563503828529/1000000000000000000:ℚ) (3768362057341,3773606102881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25441864084698,25550579217284), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25639639986380,25750110708710)⟩,⟨powerIntervalFromScaled (4346802378995519/5000000000000000:ℚ) (8155250118473,8157620147307), powerIntervalFromScaled (914944592430328529/1000000000000000000:ℚ) (8785507362979,8787128432616)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (147888991037/102789888000:ℚ) (22181358569557,22262195739002), powerIntervalFromScaled (593602842463/411159552000:ℚ) (22349789498771,22432015324017)⟩,⟨powerIntervalFromScaled (66275177460969853/125000000000000000:ℚ) (3968394206758,3973623758679), powerIntervalFromScaled (570179490425965429/1000000000000000000:ℚ) (4411653140117,4416800359470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079)⟩,⟨powerIntervalFromScaled (59524394731132353/125000000000000000:ℚ) (3393554486817,3398784273049), powerIntervalFromScaled (517013346732165429/1000000000000000000:ℚ) (3825433334446,3830674753130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25639639986380,25750110708710), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25838248347850,25950489121893)⟩,⟨powerIntervalFromScaled (109503695171257353/125000000000000000:ℚ) (8246537167855,8248802888098), powerIntervalFromScaled (922026870213565429/1000000000000000000:ℚ) (8884740642999,8886237803901)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (593602842463/411159552000:ℚ) (22349789498771,22432015324017), powerIntervalFromScaled (99274953463/68526592000:ℚ) (22518912986627,22602539057531)⟩,⟨powerIntervalFromScaled (66720899561108523/125000000000000000:ℚ) (4007329205629,4012554242993), powerIntervalFromScaled (574106206394990953/1000000000000000000:ℚ) (4455977992155,4461113378113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079), powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842)⟩,⟨powerIntervalFromScaled (60129231447146023/125000000000000000:ℚ) (3443898642661,3449133638102), powerIntervalFromScaled (522234490626090953/1000000000000000000:ℚ) (3881834679878,3887072310548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25838248347850,25950489121893), powerIntervalFromScaled (10607961647/6852659200:ℚ) (26037689726586,26151715053855)⟩,⟨powerIntervalFromScaled (110326635174596023/125000000000000000:ℚ) (8336964787789,8339125763383), powerIntervalFromScaled (929023806027390953/1000000000000000000:ℚ) (8983120548087,8984493308749)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (99274953463/68526592000:ℚ) (22518912986627,22602539057531), powerIntervalFromScaled (597696599093/411159552000:ℚ) (22688729486233,22773767424488)⟩,⟨powerIntervalFromScaled (67154134279273787/125000000000000000:ℚ) (4045287400299,4050507517467), powerIntervalFromScaled (577932923683526843/1000000000000000000:ℚ) (4499307460281,4504430671440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902)⟩,⟨powerIntervalFromScaled (60723185029698787/125000000000000000:ℚ) (3493562491853,3498801598412), powerIntervalFromScaled (527368690324926843/1000000000000000000:ℚ) (3937548481835,3942781224223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (26037689726586,26151715053855), powerIntervalFromScaled (106451414491/68526592000:ℚ) (26237964678479,26353789099944)⟩,⟨powerIntervalFromScaled (111138843528761287/125000000000000000:ℚ) (8426515695015,8428571565678), powerIntervalFromScaled (935935091229126843/1000000000000000000:ℚ) (9080628893935,9081876843398)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (597696599093/411159552000:ℚ) (22688729486233,22773767424488), powerIntervalFromScaled (18741983669/12848736000:ℚ) (22859239449437,22945700908503)⟩,⟨powerIntervalFromScaled (135149689446115771/250000000000000000:ℚ) (4082255448955,4087470286460), powerIntervalFromScaled (145414831407238597/250000000000000000:ℚ) (4541627163569,4546737909814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511)⟩,⟨powerIntervalFromScaled (122612440636565771/250000000000000000:ℚ) (3542529630234,3547771805136), powerIntervalFromScaled (133103910982438597/250000000000000000:ℚ) (3992557474536,3997784288434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (26237964678479,26353789099944), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839)⟩,⟨powerIntervalFromScaled (223880569252265771/250000000000000000:ℚ) (8515172859349,8517123339737), powerIntervalFromScaled (235690105040638597/250000000000000000:ℚ) (9177247747889,9178370554928)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (18741983669/12848736000:ℚ) (22859239449437,22945700908503), powerIntervalFromScaled (200596785241/137053184000:ℚ) (23030443326836,23118339991866)⟩,⟨powerIntervalFromScaled (543863954764581173/1000000000000000000:ℚ) (4118220353302,4123429596654), powerIntervalFromScaled (73160637316246549/125000000000000000:ℚ) (4582923059429,4588021100753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024)⟩,⟨powerIntervalFromScaled (495026419928581173/1000000000000000000:ℚ) (3590784000683,3596028255623), powerIntervalFromScaled (67171881555721549/125000000000000000:ℚ) (4046844731956,4052064636390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839), powerIntervalFromScaled (107195010533/68526592000:ℚ) (26641017517435,26760483907564)⟩,⟨powerIntervalFromScaled (901847385605381173/1000000000000000000:ℚ) (8602919500626,8604764379498), powerIntervalFromScaled (118687436262471549/125000000000000000:ℚ) (9272959425986,9273956838297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (200596785241/137053184000:ℚ) (23030443326836,23118339991866), powerIntervalFromScaled (301918617019/205579776000:ℚ) (23202341567782,23291685155553)⟩,⟨powerIntervalFromScaled (547028375511043383/1000000000000000000:ℚ) (4153169455609,4158372834078), powerIntervalFromScaled (23552397263557781/40000000000000000:ℚ) (4623181440670,4628266585977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904)⟩,⟨powerIntervalFromScaled (499515176466643383/1000000000000000000:ℚ) (3638309886913,3643555287191), powerIntervalFromScaled (21689864788961781/40000000000000000:ℚ) (4100393661903,4105605734279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (26641017517435,26760483907564), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26843796508444,26965105851495)⟩,⟨powerIntervalFromScaled (908085794570943383/1000000000000000000:ℚ) (8689739085804,8691478225179), powerIntervalFromScaled (38246080047325781/40000000000000000:ℚ) (9367746490095,9368618333471)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (301918617019/205579776000:ℚ) (23202341567782,23291685155553), powerIntervalFromScaled (50660915889/34263296000:ℚ) (23548222931551,23640495641275)⟩,⟨powerIntervalFromScaled (66974304704099653/125000000000000000:ℚ) (4029517876367,4034740099494), powerIntervalFromScaled (609709393060414823/1000000000000000000:ℚ) (4864133454804,4869131124521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254)⟩,⟨powerIntervalFromScaled (61202307932599653/125000000000000000:ℚ) (3533786746837,3539028445018), powerIntervalFromScaled (565878903758314823/1000000000000000000:ℚ) (4363267721947,4368427134264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26843796508444,26965105851495), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27251862381769,27376901763315)⟩,⟨powerIntervalFromScaled (112492491462374653/125000000000000000:ℚ) (8576428181656,8578305077179), powerIntervalFromScaled (983350005264414823/1000000000000000000:ℚ) (9758397413521,9758737488135)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (50660915889/34263296000:ℚ) (23548222931551,23640495641275), powerIntervalFromScaled (306012373649/205579776000:ℚ) (23896887110972,23992136187480)⟩,⟨powerIntervalFromScaled (67659274171494023/125000000000000000:ℚ) (4089687000266,4094900718704), powerIntervalFromScaled (616393153004004101/1000000000000000000:ℚ) (4941996870700,4946962596336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987)⟩,⟨powerIntervalFromScaled (62226423835469023/125000000000000000:ℚ) (3620247546884,3625492616718), powerIntervalFromScaled (575348055054704101/1000000000000000000:ℚ) (4470024888561,4475156393062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27251862381769,27376901763315), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27663275756618,27792104279778)⟩,⟨powerIntervalFromScaled (113954767299219023/125000000000000000:ℚ) (8739298806481,8740977031703), powerIntervalFromScaled (996389962233804101/1000000000000000000:ℚ) (9947458800705,9947533470307)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (306012373649/205579776000:ℚ) (23896887110972,23992136187480), powerIntervalFromScaled (77014812991/51394944000:ℚ) (24248337656853,24346610595443)⟩,⟨powerIntervalFromScaled (546345031145341411/1000000000000000000:ℚ) (4145614497256,4150819179158), powerIntervalFromScaled (622668485041531581/1000000000000000000:ℚ) (5015454071882,5020388058799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107)⟩,⟨powerIntervalFromScaled (505647119223441411/1000000000000000000:ℚ) (3703549062436,3708794596599), powerIntervalFromScaled (584461462407931581/1000000000000000000:ℚ) (4573531937893,4578632915186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27663275756618,27792104279778), powerIntervalFromScaled (2744939917/1713164800:ℚ) (28078040987506,28210718065674)⟩,⟨powerIntervalFromScaled (922983895709941411/1000000000000000000:ℚ) (8898176771215,8899657033313), powerIntervalFromScaled (1009079232064631581/1000000000000000000:ℚ) (10132333613015,10132523690978)⟩⟩])

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (77014812991/51394944000:ℚ) (24248337656853,24346610595443), powerIntervalFromScaled (103368710093/68526592000:ℚ) (24602578100817,24703922646153)⟩,⟨powerIntervalFromScaled (551004765842574201/1000000000000000000:ℚ) (4197217292885,4202412683211), powerIntervalFromScaled (314266510873820529/500000000000000000:ℚ) (5084408940315,5089311739045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594)⟩,⟨powerIntervalFromScaled (513123571591474201/1000000000000000000:ℚ) (3783582675982,3788826140615), powerIntervalFromScaled (296608436345870529/500000000000000000:ℚ) (4673669666297,4678737933338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (28078040987506,28210718065674), powerIntervalFromScaled (55270596361/34263296000:ℚ) (28496162404963,28632747760413)⟩,⟨powerIntervalFromScaled (933975098907874201/1000000000000000000:ℚ) (9052942693254,9054226233375), powerIntervalFromScaled (510707766586820529/500000000000000000:ℚ) (10313008925215,10313462498732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (103368710093/68526592000:ℚ) (24602578100817,24703922646153), powerIntervalFromScaled (9180970841/6046464000:ℚ) (24959611955526,25064076100554)⟩,⟨powerIntervalFromScaled (555251249704195951/1000000000000000000:ℚ) (4244417572489,4249603672198), powerIntervalFromScaled (158496109108122793/250000000000000000:ℚ) (5148770410186,5153642896138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778)⟩,⟨powerIntervalFromScaled (520238706823495951/1000000000000000000:ℚ) (3860244702423,3865483921977), powerIntervalFromScaled (150403018163722793/250000000000000000:ℚ) (4770323599087,4775357394412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (28496162404963,28632747760413), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28917644315829,29058197978339)⟩,⟨powerIntervalFromScaled (944609680118795951/1000000000000000000:ℚ) (9203480872986,9204569451913), powerIntervalFromScaled (258349156052747793/250000000000000000:ℚ) (10489434031498,10490149267868)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (9180970841/6046464000:ℚ) (24959611955526,25064076100554), powerIntervalFromScaled (13176948551/8565824000:ℚ) (25682073854413,25792922165397)⟩,⟨powerIntervalFromScaled (526512976914990937/1000000000000000000:ℚ) (3928245428462,3933479065640), powerIntervalFromScaled (168901297064450219/250000000000000000:ℚ) (5648422985727,5653022218786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542)⟩,⟨powerIntervalFromScaled (494421125085990937/1000000000000000000:ℚ) (3584390287350,3589634320062), powerIntervalFromScaled (162319894918075219/250000000000000000:ℚ) (5330698732473,5335479383473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28917644315829,29058197978339), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29770706728406,29919378317585)⟩,⟨powerIntervalFromScaled (922316212945290937/1000000000000000000:ℚ) (8888802189552,8890294245238), powerIntervalFromScaled (272062700869150219/250000000000000000:ℚ) (11308994552631,11310979824863)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (13176948551/8565824000:ℚ) (25682073854413,25792922165397), powerIntervalFromScaled (160170260927/102789888000:ℚ) (26415751084180,26533178485537)⟩,⟨powerIntervalFromScaled (53151945981871549/100000000000000000:ℚ) (3982772105840,3988000053727), powerIntervalFromScaled (684992891268161673/1000000000000000000:ℚ) (5763109484923,5767636903966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040)⟩,⟨powerIntervalFromScaled (50542552906931549/100000000000000000:ℚ) (3701185189465,3706430747544), powerIntervalFromScaled (664927025018461673/1000000000000000000:ℚ) (5518853470700,5523529843908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29770706728406,29919378317585), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30637262216918,30794295508142)⟩,⟨powerIntervalFromScaled (94038274721801549/100000000000000000:ℚ) (9143553207025,9144719820987), powerIntervalFromScaled (1111104593528661673/1000000000000000000:ℚ) (11656083353598,11658632454586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (160170260927/102789888000:ℚ) (26415751084180,26533178485537), powerIntervalFromScaled (81108569621/51394944000:ℚ) (27160671086223,27284874450574)⟩,⟨powerIntervalFromScaled (534830706059058111/1000000000000000000:ℚ) (4018964799556,4024188382919), powerIntervalFromScaled (692693897369665943/1000000000000000000:ℚ) (5857727948957,5862193670459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040), powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606)⟩,⟨powerIntervalFromScaled (514944107102358111/1000000000000000000:ℚ) (3803152116555,3808394706158), powerIntervalFromScaled (679101638472865943/1000000000000000000:ℚ) (5691053494971,5695626417453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30637262216918,30794295508142), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31517344411847,31682985592442)⟩,⟨powerIntervalFromScaled (956981819332858111/1000000000000000000:ℚ) (9379591180664,9380447236599), powerIntervalFromScaled (1132505011556465943/1000000000000000000:ℚ) (11984055982516,11987151442618)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81108569621/51394944000:ℚ) (27160671086223,27284874450574), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (230343554311037231/500000000000000000:ℚ) (3233777957271,3238984084035), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (223609035998087231/500000000000000000:ℚ) (3096985251945,3102162201155), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31517344411847,31682985592442), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (448177220592237231/500000000000000000:ℚ) (8526701146145,8528637825590), powerIntervalFromScaled (311017484095844103/250000000000000000:ℚ) (13739029809522,13745258788908)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T23Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T23Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T23Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T23Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T23Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T23Pack4Fast.wy smallRowParametersB9T23Pack4Fast.wz smallRowParametersB9T23Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T24Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(409375663/642436800:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(8164996273129/8000000000000:ℚ),(2462564273129/8000000000000:ℚ),(36257/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (31885837/160609200:ℚ) (285246474941,289895859246)⟩,⟨powerIntervalFromScaled (14262323746937231/500000000000000000:ℚ) (56213602888,56630146996), powerIntervalFromScaled (88712239271846549/125000000000000000:ℚ) (6068349337867,6072669956434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (1263498283/12848736000:ℚ) (60809488518,62236363401)⟩,⟨powerIntervalFromScaled (3040474425787231/500000000000000000:ℚ) (5916789547,5979785432), powerIntervalFromScaled (78144624415146549/125000000000000000:ℚ) (5044677770761,5049598703634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (44982853/535364000:ℚ) (43020478016,44099255071)⟩,⟨powerIntervalFromScaled (2151023900687231/500000000000000000:ℚ) (3574058351,3614706703), powerIntervalFromScaled (78144624415146549/125000000000000000:ℚ) (5044677770761,5049598703634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (285246474941,289895859246), powerIntervalFromScaled (12240313/200761500:ℚ) (21244504262,21847184709)⟩,⟨powerIntervalFromScaled (131230272672565771/250000000000000000:ℚ) (3910957296388,3916192512956), powerIntervalFromScaled (911251794743896209/1000000000000000000:ℚ) (8733904539669,8735589414456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1263498283/12848736000:ℚ) (60809488518,62236363401), powerIntervalFromScaled (943419449/6424368000:ℚ) (146934477496,149780394044)⟩,⟨powerIntervalFromScaled (128031942439190771/250000000000000000:ℚ) (3772891924897,3778135806691), powerIntervalFromScaled (888485845159396209/1000000000000000000:ℚ) (8417890246312,8419956299748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (43020478016,44099255071), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (126245720258590771/250000000000000000:ℚ) (3696464538517,3701710137918), powerIntervalFromScaled (886672134326396209/1000000000000000000:ℚ) (8392871541050,8394967059117)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (21244504262,21847184709), powerIntervalFromScaled (306312941/1606092000:ℚ) (261137256873,265500221953)⟩,⟨powerIntervalFromScaled (213501275334191113/250000000000000000:ℚ) (7946280173960,7948883478956), powerIntervalFromScaled (124403913906065071/125000000000000000:ℚ) (9930613969318,9930712494676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (943419449/6424368000:ℚ) (146934477496,149780394044), powerIntervalFromScaled (6924014977/25697472000:ℚ) (558507119470,565879599661)⟩,⟨powerIntervalFromScaled (205991790891491113/250000000000000000:ℚ) (7542452797041,7545484548593), powerIntervalFromScaled (122832789240640071/125000000000000000:ℚ) (9748458448930,9748812332569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (5106487/16730125:ℚ) (734802624069,743574466380)⟩,⟨powerIntervalFromScaled (201549419223516113/250000000000000000:ℚ) (7306691741094,7309959498659), powerIntervalFromScaled (121951812068802571/125000000000000000:ℚ) (9646782041046,9647276361265)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (261137256873,265500221953), powerIntervalFromScaled (821016319/3212184000:ℚ) (497293777341,504124159771)⟩,⟨powerIntervalFromScaled (945658699567478621/1000000000000000000:ℚ) (9218372423127,9219441524688), powerIntervalFromScaled (101430731902933903/100000000000000000:ℚ) (10208781400125,10209082411804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6924014977/25697472000:ℚ) (558507119470,565879599661), powerIntervalFromScaled (3399673427/10278988800:ℚ) (876740315198,886494629891)⟩,⟨powerIntervalFromScaled (907421652555478621/1000000000000000000:ℚ) (8680483266973,8682233738221), powerIntervalFromScaled (98457033276963903/100000000000000000:ℚ) (9776042197622,9776357721402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (734802624069,743574466380), powerIntervalFromScaled (396278647/1070728000:ℚ) (1122812724635,1134028869295)⟩,⟨powerIntervalFromScaled (882668228615078621/1000000000000000000:ℚ) (8337723564480,8339883655237), powerIntervalFromScaled (96694078230973903/100000000000000000:ℚ) (9522109145403,9522773582230)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (497293777341,504124159771), powerIntervalFromScaled (74016923/256974720:ℚ) (646799053448,654899968319)⟩,⟨powerIntervalFromScaled (243477512993569511/250000000000000000:ℚ) (9622242843478,9622770829686), powerIntervalFromScaled (252186681499715939/250000000000000000:ℚ) (10127477614388,10127660673566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3399673427/10278988800:ℚ) (876740315198,886494629891), powerIntervalFromScaled (37147071451/102789888000:ℚ) (1065474877904,1076374678101)⟩,⟨powerIntervalFromScaled (232940645249019511/250000000000000000:ℚ) (9021721263713,9023044794461), powerIntervalFromScaled (242700518053290939/250000000000000000:ℚ) (9577547169286,9578136245728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1122812724635,1134028869295), powerIntervalFromScaled (862020773/2141456000:ℚ) (1350762102657,1363109616538)⟩,⟨powerIntervalFromScaled (225772271788094511/250000000000000000:ℚ) (8620178398657,8622002356438), powerIntervalFromScaled (236548707817365939/250000000000000000:ℚ) (9225986093823,9227045223873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (646799053448,654899968319), powerIntervalFromScaled (257351689/803046000:ℚ) (817957086370,827318342658)⟩,⟨powerIntervalFromScaled (60928793190999301/62500000000000000:ℚ) (9635926950266,9636436173847), powerIntervalFromScaled (1009595769190115623/1000000000000000000:ℚ) (10139878688154,10140079678249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37147071451/102789888000:ℚ) (1065474877904,1076374678101), powerIntervalFromScaled (1679058693/4282912000:ℚ) (1274438251608,1286428138100)⟩,⟨powerIntervalFromScaled (58059356969486801/62500000000000000:ℚ) (8982076969623,8983451057954), powerIntervalFromScaled (967728186744515623/1000000000000000000:ℚ) (9533406023084,9534055140529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1350762102657,1363109616538), powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627)⟩,⟨powerIntervalFromScaled (56004183559943051/62500000000000000:ℚ) (8522717687980,8524659138681), powerIntervalFromScaled (939199464269215623/1000000000000000000:ℚ) (9126799122333,9127987452871)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (817957086370,827318342658), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1011235702082,1021823278716)⟩,⟨powerIntervalFromScaled (485673855233073787/500000000000000000:ℚ) (9585389239076,9585967618375), powerIntervalFromScaled (251519164003710907/250000000000000000:ℚ) (10088509657889,10088636514005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679058693/4282912000:ℚ) (1274438251608,1286428138100), powerIntervalFromScaled (43447745813/102789888000:ℚ) (1503962762754,1516969730342)⟩,⟨powerIntervalFromScaled (460916532651773787/500000000000000000:ℚ) (8882020500361,8883521078906), powerIntervalFromScaled (240107134872760907/250000000000000000:ℚ) (9428839289085,9429629475737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1876484306662,1890810103377)⟩,⟨powerIntervalFromScaled (442224514000023787/500000000000000000:ℚ) (8362237412468,8364368863884), powerIntervalFromScaled (231921458518160907/250000000000000000:ℚ) (8964281840640,8965678541839)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1011235702082,1021823278716), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1227066144178,1238823636242)⟩,⟨powerIntervalFromScaled (120422527535742291/125000000000000000:ℚ) (9471078285189,9471811685562), powerIntervalFromScaled (998200793644173797/1000000000000000000:ℚ) (9973803151320,9973840430539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43447745813/102789888000:ℚ) (1503962762754,1516969730342), powerIntervalFromScaled (23299041497/51394944000:ℚ) (1754360525983,1768294802228)⟩,⟨powerIntervalFromScaled (113804137960917291/125000000000000000:ℚ) (8722477136433,8724176082225), powerIntervalFromScaled (948928087576973797/1000000000000000000:ℚ) (9264832006712,9265840121822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1876484306662,1890810103377), powerIntervalFromScaled (107041121/214145600:ℚ) (2174960053976,2190094578160)⟩,⟨powerIntervalFromScaled (108531640761767291/125000000000000000:ℚ) (8140123480575,8142510653741), powerIntervalFromScaled (911675933186173797/1000000000000000000:ℚ) (8739826566816,8741504141207)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1227066144178,1238823636242), powerIntervalFromScaled (144618763/321218400:ℚ) (1727958474301,1741803100069)⟩,⟨powerIntervalFromScaled (115583152900786419/125000000000000000:ℚ) (8921797120388,8923247604880), powerIntervalFromScaled (124169802225232871/125000000000000000:ℚ) (9903404190672,9903541164781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23299041497/51394944000:ℚ) (1754360525983,1768294802228), powerIntervalFromScaled (13224689339/25697472000:ℚ) (2318938174719,2334394327779)⟩,⟨powerIntervalFromScaled (108175762554411419/125000000000000000:ℚ) (8101272933130,8103703955481), powerIntervalFromScaled (117578622452670371/125000000000000000:ℚ) (9147040818330,9148202906168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2174960053976,2190094578160), powerIntervalFromScaled (151167271/267682000:ℚ) (2844755394848,2861057220315)⟩,⟨powerIntervalFromScaled (101592476397711419/125000000000000000:ℚ) (7393218006537,7396400387587), powerIntervalFromScaled (112321128352757871/125000000000000000:ℚ) (8557404450049,8559304265291)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1727958474301,1741803100069), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (477447076285062769/500000000000000000:ℚ) (9349801110740,9350696832372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13224689339/25697472000:ℚ) (2318938174719,2334394327779), powerIntervalFromScaled (409375663/642436800:ℚ) (3710577810122,3727336713011)⟩,⟨powerIntervalFromScaled (371543547816967907/500000000000000000:ℚ) (6488641002980,6492641301927), powerIntervalFromScaled (447898091264162769/500000000000000000:ℚ) (8518966836850,8520912777776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2844755394848,2861057220315), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (421607230257712769/500000000000000000:ℚ) (7800452593716,7803214066228)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T24Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (674132563/803046000:ℚ) (6804727547547,6816645239412)⟩,⟨powerIntervalFromScaled (1115063690147/2500000000000:ℚ) (3084962744249,3090136722819), powerIntervalFromScaled (440104187760476213/500000000000000000:ℚ) (8303899236004,8306098674985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/642436800:ℚ) (3710577810122,3727336713011), powerIntervalFromScaled (11337850441/12848736000:ℚ) (7594071811090,7603577842133)⟩,⟨powerIntervalFromScaled (3673322157867/10000000000000:ℚ) (2325175994844,2330014224767), powerIntervalFromScaled (405396090325026213/500000000000000000:ℚ) (7367425274720,7370633257346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101)⟩,⟨powerIntervalFromScaled (2257283386899/10000000000000:ℚ) (1143983904671,1147523474699), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6804727547547,6816645239412), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (173588030428308887/250000000000000000:ℚ) (5878164842654,5882616950922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11337850441/12848736000:ℚ) (7594071811090,7603577842133), powerIntervalFromScaled (2414697937/2141456000:ℚ) (13008179039576,13023809714955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (153854423839733887/250000000000000000:ℚ) (4930608996572,4935579503924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118322020030333887/250000000000000000:ℚ) (3363419801966,3368645961887)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (588930576881696209/1000000000000000000:ℚ) (4624561326250,4629646020660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/2141456000:ℚ) (13008179039576,13023809714955), powerIntervalFromScaled (17638524803/12848736000:ℚ) (20014652807260,20078167796197)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (634698988438996209/1000000000000000000:ℚ) (5157225477289,5162093895636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (971279269827796209/1000000000000000000:ℚ) (9584405480196,9584985201913)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23885847826114,23981002304976)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (83943916230121549/125000000000000000:ℚ) (5599122253872,5603751342663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17638524803/12848736000:ℚ) (20014652807260,20078167796197), powerIntervalFromScaled (12809128929/8565824000:ℚ) (24138122443705,24235444555299)⟩,⟨powerIntervalFromScaled (32017062088390937/1000000000000000000:ℚ) (66513111899,66989914399), powerIntervalFromScaled (87124444359159049/125000000000000000:ℚ) (5910790100778,5915220267474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085), powerIntervalFromScaled (429021187/267682000:ℚ) (28095868522913,28228711656487)⟩,⟨powerIntervalFromScaled (365886890014790937/1000000000000000000:ℚ) (2311861688777,2316691170943), powerIntervalFromScaled (137040283124009049/125000000000000000:ℚ) (11431204048042,11433386130598)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23885847826114,23981002304976), powerIntervalFromScaled (4988825059/3212184000:ℚ) (26225472068144,26341184060452)⟩,⟨powerIntervalFromScaled (281840380252458111/1000000000000000000:ℚ) (1580749787659,1584910264160), powerIntervalFromScaled (665793448759661673/1000000000000000000:ℚ) (5529331532186,5534001826853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12809128929/8565824000:ℚ) (24138122443705,24235444555299), powerIntervalFromScaled (16001022151/10278988800:ℚ) (26357982210333,26474888142340)⟩,⟨powerIntervalFromScaled (307067842011558111/1000000000000000000:ℚ) (1790996613664,1795390965616), powerIntervalFromScaled (679163856948461673/1000000000000000000:ℚ) (5691813003942,5696385453540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (28095868522913,28228711656487), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30646607819509,30803731911515)⟩,⟨powerIntervalFromScaled (702842449932358111/1000000000000000000:ℚ) (5983153193143,5987533780172), powerIntervalFromScaled (1112048233865961673/1000000000000000000:ℚ) (11670485104731,11673057922927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (26225472068144,26341184060452), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (183583603407087231/500000000000000000:ℚ) (2323654724519,2328491960451), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16001022151/10278988800:ℚ) (26357982210333,26474888142340), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (190209110516537231/500000000000000000:ℚ) (2446807529066,2451720716937), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30646607819509,30803731911515), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (404640390975337231/500000000000000000:ℚ) (7347429102641,7350656844812), powerIntervalFromScaled (311017484095844103/250000000000000000:ℚ) (13739029809522,13745258788908)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB9T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T24Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T24Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (322836769/535364000:ℚ) (3286505940733,3303171200443)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (380041987/755808000:ℚ) (2203556600725,2218758373215)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54191120964221549/125000000000000000:ℚ) (2959872281893,2965011340337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (221487453/428291200:ℚ) (2343915501633,2359423232671)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54191120964221549/125000000000000000:ℚ) (2959872281893,2965011340337)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3286505940733,3303171200443), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4218934732571,4235517012216)⟩,⟨powerIntervalFromScaled (25888526984890771/250000000000000000:ℚ) (367681729239,369416355134), powerIntervalFromScaled (199028292210447427/500000000000000000:ℚ) (2613793119552,2618795252655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380041987/755808000:ℚ) (2203556600725,2218758373215), powerIntervalFromScaled (4989435291/8565824000:ℚ) (3045235928198,3061738692185)⟩,⟨powerIntervalFromScaled (55232984985665771/250000000000000000:ℚ) (1108748808839,1112228938423), powerIntervalFromScaled (253175759210847427/500000000000000000:ℚ) (3711066573177,3716312017000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2343915501633,2359423232671), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3297653857312,3314324630847)⟩,⟨powerIntervalFromScaled (48918336519115771/250000000000000000:ℚ) (929030884550,932181786751), powerIntervalFromScaled (246157814165447427/500000000000000000:ℚ) (3562177828418,3567420962596)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4218934732571,4235517012216), powerIntervalFromScaled (1524218139/2141456000:ℚ) (4733076613692,4749196670822)⟩,⟨powerIntervalFromScaled (124949220863729513/500000000000000000:ℚ) (1326690851452,1330514789102), powerIntervalFromScaled (96943242900735317/250000000000000000:ℚ) (2516015981645,2520967943888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4989435291/8565824000:ℚ) (3045235928198,3061738692185), powerIntervalFromScaled (31983490061/51394944000:ℚ) (3522183690341,3538929794552)⟩,⟨powerIntervalFromScaled (185462564677229513/500000000000000000:ℚ) (2358377455944,2363237027687), powerIntervalFromScaled (126285713010060317/250000000000000000:ℚ) (3698170342561,3703415928022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3297653857312,3314324630847), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3841633669238,3858375692401)⟩,⟨powerIntervalFromScaled (169490269784779513/500000000000000000:ℚ) (2068438899502,2073088499497), powerIntervalFromScaled (119975264782210317/250000000000000000:ℚ) (3432091685886,3437325554347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524218139/2141456000:ℚ) (4733076613692,4749196670822), powerIntervalFromScaled (120138137/160609200:ℚ) (5279624591751,5294975297384)⟩,⟨powerIntervalFromScaled (278333847514594803/1000000000000000000:ℚ) (1552184000531,1556309733178), powerIntervalFromScaled (408954547450096209/1000000000000000000:ℚ) (2718677602010,2723727759978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31983490061/51394944000:ℚ) (3522183690341,3538929794552), powerIntervalFromScaled (4253796047/6424368000:ℚ) (4037213872611,4053893119431)⟩,⟨powerIntervalFromScaled (402442065309894803/1000000000000000000:ℚ) (2655844383566,2660866478570), powerIntervalFromScaled (530043839785196209/1000000000000000000:ℚ) (3966676330630,3971906069244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3841633669238,3858375692401), powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716)⟩,⟨powerIntervalFromScaled (363068486181394803/1000000000000000000:ℚ) (2285967681339,2290779836985), powerIntervalFromScaled (498098841895496209/1000000000000000000:ℚ) (3623292926208,3628538060739)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5279624591751,5294975297384), powerIntervalFromScaled (3281307341/4282912000:ℚ) (5565152501594,5579997343671)⟩,⟨powerIntervalFromScaled (80638847291241113/250000000000000000:ℚ) (1924078139057,1928602039161), powerIntervalFromScaled (7735718483691247/20000000000000000:ℚ) (2506692720119,2511639618817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/6424368000:ℚ) (4037213872611,4053893119431), powerIntervalFromScaled (70107615067/102789888000:ℚ) (4309159419576,4325680246580)⟩,⟨powerIntervalFromScaled (111996774718516113/250000000000000000:ℚ) (3104745548108,3109924379469), powerIntervalFromScaled (10220539921971247/20000000000000000:ℚ) (3761085256183,3766329548521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4743274582698,4759382810259)⟩,⟨powerIntervalFromScaled (101154210626541113/250000000000000000:ℚ) (2676775652819,2681807329219), powerIntervalFromScaled (9432558005177247/20000000000000000:ℚ) (3346248269675,3351472191358)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (3281307341/4282912000:ℚ) (5565152501594,5579997343671), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5858902316872,5873157370979)⟩,⟨powerIntervalFromScaled (325813090255118721/1000000000000000000:ℚ) (1952449139654,1956998927805), powerIntervalFromScaled (97055235235712687/250000000000000000:ℚ) (2520250901803,2525205147791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70107615067/102789888000:ℚ) (4309159419576,4325680246580), powerIntervalFromScaled (12025748897/17131648000:ℚ) (4590802141126,4607076732408)⟩,⟨powerIntervalFromScaled (452421154112218721/1000000000000000000:ℚ) (3149608383328,3154797555803), powerIntervalFromScaled (128455062286162687/250000000000000000:ℚ) (3791067717578,3796310864516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4743274582698,4759382810259), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5066963287131,5082645421507)⟩,⟨powerIntervalFromScaled (404864285202318721/1000000000000000000:ℚ) (2679160441219,2684193194427), powerIntervalFromScaled (117602183208112687/250000000000000000:ℚ) (3333655766218,3338877966746)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5858902316872,5873157370979), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6160912577468,6174491614268)⟩,⟨powerIntervalFromScaled (65153664193478619/200000000000000000:ℚ) (1952058366852,1956607802443), powerIntervalFromScaled (386369659146096449/1000000000000000000:ℚ) (2502764098532,2507708848766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12025748897/17131648000:ℚ) (4590802141126,4607076732408), powerIntervalFromScaled (74201371697/102789888000:ℚ) (4882198017725,4898135269237)⟩,⟨powerIntervalFromScaled (90680791094098619/200000000000000000:ℚ) (3159579440959,3164770787649), powerIntervalFromScaled (513179676720696449/1000000000000000000:ℚ) (3784185292788,3789428732624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5066963287131,5082645421507), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5402340890826,5417482553396)⟩,⟨powerIntervalFromScaled (80293845410918619/200000000000000000:ℚ) (2646497935356,2651515676137), powerIntervalFromScaled (465563562120196449/1000000000000000000:ℚ) (3283758513955,3288973225498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6160912577468,6174491614268), powerIntervalFromScaled (878544601/1070728000:ℚ) (6471221117100,6484035636341)⟩,⟨powerIntervalFromScaled (322449908784140109/1000000000000000000:ℚ) (1923161698644,1927684752611), powerIntervalFromScaled (47658062990990071/125000000000000000:ℚ) (2454740229669,2459658002023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74201371697/102789888000:ℚ) (4882198017725,4898135269237), powerIntervalFromScaled (19062062503/25697472000:ℚ) (5183401773169,5198907351913)⟩,⟨powerIntervalFromScaled (450962737226940109/1000000000000000000:ℚ) (3134830168661,3140016035914), powerIntervalFromScaled (63641994987777571/125000000000000000:ℚ) (3740829501548,3746074375109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5402340890826,5417482553396), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5749475704824,5763958457119)⟩,⟨powerIntervalFromScaled (394457626706340109/1000000000000000000:ℚ) (2579441214678,2584426325727), powerIntervalFromScaled (57140209074015071/125000000000000000:ℚ) (3197386939406,3202586123898)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6471221117100,6484035636341), powerIntervalFromScaled (431016251/513949440:ℚ) (6789865091779,6801824355086)⟩,⟨powerIntervalFromScaled (315888680035978621/1000000000000000000:ℚ) (1866426122700,1870895568712), powerIntervalFromScaled (372940281275262577/1000000000000000000:ℚ) (2377063580438,2381934869878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19062062503/25697472000:ℚ) (5183401773169,5198907351913), powerIntervalFromScaled (26098376109/34263296000:ℚ) (5494466936337,5509443336974)⟩,⟨powerIntervalFromScaled (445126781847178621/1000000000000000000:ℚ) (3075912738250,3081084436614), powerIntervalFromScaled (501722215668362577/1000000000000000000:ℚ) (3661749214146,3666994852840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5749475704824,5763958457119), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6108434488306,6122135906200)⟩,⟨powerIntervalFromScaled (383857524924578621/1000000000000000000:ℚ) (2479096162885,2484027783198), powerIntervalFromScaled (445114822502862577/1000000000000000000:ℚ) (3075792361793,3080964029572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6789865091779,6801824355086), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7116881006538,7127892069041)⟩,⟨powerIntervalFromScaled (30611773656381873/100000000000000000:ℚ) (1782930362718,1787316419398), powerIntervalFromScaled (36143453553873903/100000000000000000:ℚ) (2270997736248,2275799684535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26098376109/34263296000:ℚ) (5494466936337,5509443336974), powerIntervalFromScaled (40171003321/51394944000:ℚ) (5815445898349,5829792497388)⟩,⟨powerIntervalFromScaled (43592769372911873/100000000000000000:ℚ) (2983757531865,2988903830556), powerIntervalFromScaled (49097435108293903/100000000000000000:ℚ) (3548050281951,3553292742035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6108434488306,6122135906200), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6479282525734,6492076270352)⟩,⟨powerIntervalFromScaled (36969931643271873/100000000000000000:ℚ) (2347033361792,2351885717007), powerIntervalFromScaled (42957759588603903/100000000000000000:ℚ) (2920658101460,2925784676229)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7116881006538,7127892069041), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7452304740537,7462272481416)⟩,⟨powerIntervalFromScaled (73293200166144511/250000000000000000:ℚ) (1674176160086,1678445193899), powerIntervalFromScaled (86697000769790939/250000000000000000:ℚ) (2138196706166,2142901832508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40171003321/51394944000:ℚ) (5815445898349,5829792497388), powerIntervalFromScaled (82388884957/102789888000:ℚ) (6146389965578,6160003073317)⟩,⟨powerIntervalFromScaled (105849935368619511/250000000000000000:ℚ) (2859677558768,2864783225918), powerIntervalFromScaled (119232878474515939/250000000000000000:ℚ) (3401200895982,3406431541565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6479282525734,6492076270352), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6862083698202,6873839583755)⟩,⟨powerIntervalFromScaled (88004022607669511/250000000000000000:ℚ) (2185311924065,2190052710586), powerIntervalFromScaled (102636962789890939/250000000000000000:ℚ) (2734119961817,2739176697978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7452304740537,7462272481416), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7796171570710,7804998722705)⟩,⟨powerIntervalFromScaled (17318290815705551/62500000000000000:ℚ) (1542111881969,1546225186007), powerIntervalFromScaled (329045200481215623/1000000000000000000:ℚ) (1980725576611,1985300581467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82388884957/102789888000:ℚ) (6146389965578,6160003073317), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6487349408918,6500122319285)⟩,⟨powerIntervalFromScaled (25473768337080551/62500000000000000:ℚ) (2705380324439,2710424717819), powerIntervalFromScaled (459636677977115623/1000000000000000000:ℚ) (3223043209339,3228247349234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6862083698202,6873839583755), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315)⟩,⟨powerIntervalFromScaled (20677754030643051/62500000000000000:ℚ) (1996518220556,2001107058079), powerIntervalFromScaled (388067304714715623/1000000000000000000:ℚ) (2518798235771,2523751699531)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7796171570710,7804998722705), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (174036421464612769/500000000000000000:ℚ) (2149745752377,2154459755596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6487349408918,6500122319285), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (239477529554212769/500000000000000000:ℚ) (3422241389082,3427474273047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (200999972523012769/500000000000000000:ℚ) (2651595476043,2656615597434)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3196156732273/10000000000000:ℚ) (1898588468437,1903088601068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13324931907381,13342408862157)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (111859831936726213/500000000000000000:ℚ) (1129185824739,1132700622358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1988933449213/5000000000000:ℚ) (2611212048952,2616212925551)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15436033061295,15466661960584)⟩,⟨powerIntervalFromScaled (57223902230444511/250000000000000000:ℚ) (1167439747874,1171018025299), powerIntervalFromScaled (365561870593315623/1000000000000000000:ℚ) (2308870920411,2313698422569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13324931907381,13342408862157), powerIntervalFromScaled (1189015421/1007744000:ℚ) (14365594815774,14389376813543)⟩,⟨powerIntervalFromScaled (29128309886069511/250000000000000000:ℚ) (436578776015,438531105480), powerIntervalFromScaled (257833355889215623/1000000000000000000:ℚ) (1388494521114,1392406254923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426), powerIntervalFromScaled (10750315417/8565824000:ℚ) (16445535186537,16482934463994)⟩,⟨powerIntervalFromScaled (76642819342569511/250000000000000000:ℚ) (1786779431438,1791169452950), powerIntervalFromScaled (467189120934315623/1000000000000000000:ℚ) (3300472780896,3305690120597)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15436033061295,15466661960584), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16458866559448,16496357191294)⟩,⟨powerIntervalFromScaled (284294421674078621/1000000000000000000:ℚ) (1600838380463,1605022848360), powerIntervalFromScaled (43467676384603903/100000000000000000:ℚ) (2971293922404,2976436477188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1189015421/1007744000:ℚ) (14365594815774,14389376813543), powerIntervalFromScaled (31343332393/25697472000:ℚ) (15448913423355,15479626836295)⟩,⟨powerIntervalFromScaled (177250597121978621/1000000000000000000:ℚ) (804409277478,807303182613), powerIntervalFromScaled (33300372834613903/100000000000000000:ℚ) (2015530258219,2020135512044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/8565824000:ℚ) (16445535186537,16482934463994), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17716821103933,17763149935992)⟩,⟨powerIntervalFromScaled (385244634198278621/1000000000000000000:ℚ) (2492156021627,2497094926611), powerIntervalFromScaled (56135603831583903/100000000000000000:ℚ) (4312562321777,4317733691308)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16458866559448,16496357191294), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16983679033947,17024805033679)⟩,⟨powerIntervalFromScaled (361360128363040109/1000000000000000000:ℚ) (2270316766171,2275118246795), powerIntervalFromScaled (55557033130327571/125000000000000000:ℚ) (3069165949793,3074335923576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31343332393/25697472000:ℚ) (15448913423355,15479626836295), powerIntervalFromScaled (42473402629/34263296000:ℚ) (16006653251671,16041073035799)⟩,⟨powerIntervalFromScaled (260364814753740109/1000000000000000000:ℚ) (1408396360411,1412335521922), powerIntervalFromScaled (43260383156827571/125000000000000000:ℚ) (2131868519289,2136568743939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17716821103933,17763149935992), powerIntervalFromScaled (22616024897/17131648000:ℚ) (18371791886200,18422887006453)⟩,⟨powerIntervalFromScaled (487155582811540109/1000000000000000000:ℚ) (3507924099461,3513164206688), powerIntervalFromScaled (73033057790002571/125000000000000000:ℚ) (4571286632603,4576388307785)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16983679033947,17024805033679), powerIntervalFromScaled (331943657/256974720:ℚ) (17517454588645,17562354532997)⟩,⟨powerIntervalFromScaled (77241077157778619/200000000000000000:ℚ) (2501214252913,2506158153158), powerIntervalFromScaled (473115344132996449/1000000000000000000:ℚ) (3361631879361,3366857812072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42473402629/34263296000:ℚ) (16006653251671,16041073035799), powerIntervalFromScaled (64733543101/51394944000:ℚ) (16575157672817,16613447300571)⟩,⟨powerIntervalFromScaled (57700561512258619/200000000000000000:ℚ) (1635472381611,1639697370212), powerIntervalFromScaled (378224620890396449/1000000000000000000:ℚ) (2426283160467,2431184316394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22616024897/17131648000:ℚ) (18371791886200,18422887006453), powerIntervalFromScaled (11493911459/8565824000:ℚ) (19039702323203,19095768503668)⟩,⟨powerIntervalFromScaled (105003334202838619/200000000000000000:ℚ) (3911994638888,3917229763753), powerIntervalFromScaled (626456741200096449/1000000000000000000:ℚ) (5059962416411,5064876425606)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17517454588645,17562354532997), powerIntervalFromScaled (5610017971/4282912000:ℚ) (18060217319907,18109031447813)⟩,⟨powerIntervalFromScaled (409494286217518721/1000000000000000000:ℚ) (2723905699305,2728958098322), powerIntervalFromScaled (125064833970887687/250000000000000000:ℚ) (3646207779084,3651453283664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64733543101/51394944000:ℚ) (16575157672817,16613447300571), powerIntervalFromScaled (131513964517/102789888000:ℚ) (17154459331471,17196784518033)⟩,⟨powerIntervalFromScaled (315264594634718721/1000000000000000000:ℚ) (1861057395646,1865521642645), powerIntervalFromScaled (102258660726387687/250000000000000000:ℚ) (2719453235459,2724503726811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (19039702323203,19095768503668), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19720592567207,19781837365520)⟩,⟨powerIntervalFromScaled (561719059673318721/1000000000000000000:ℚ) (4316625256451,4321795699040), powerIntervalFromScaled (166884981913562687/250000000000000000:ℚ) (5550471431668,5555129376624)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (18060217319907,18109031447813), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18334976332212,18385800656764)⟩,⟨powerIntervalFromScaled (111949073370666529/250000000000000000:ℚ) (3102819551672,3107997918491), powerIntervalFromScaled (9958968980721247/20000000000000000:ℚ) (3621699500725,3626944601860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131513964517/102789888000:ℚ) (17154459331471,17196784518033), powerIntervalFromScaled (265074807349/205579776000:ℚ) (17448169212406,17492575016093)⟩,⟨powerIntervalFromScaled (89305123659766529/250000000000000000:ℚ) (2232532153989,2237307226737), powerIntervalFromScaled (8172517699379247/20000000000000000:ℚ) (2715495605788,2720544392764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19720592567207,19781837365520), powerIntervalFromScaled (47091039899/34263296000:ℚ) (20065917521087,20129830324881)⟩,⟨powerIntervalFromScaled (153458454553166529/250000000000000000:ℚ) (4912135748516,4917113932987), powerIntervalFromScaled (13447028316955247/20000000000000000:ℚ) (5608841712384,5613464963977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18334976332212,18385800656764), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (114668189188316113/250000000000000000:ℚ) (3213202384690,3218404658407), powerIntervalFromScaled (254962892945282809/500000000000000000:ℚ) (3749285519146,3754530169023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265074807349/205579776000:ℚ) (17448169212406,17492575016093), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072)⟩,⟨powerIntervalFromScaled (92498011193166113/250000000000000000:ℚ) (2349740811794,2354594896438), powerIntervalFromScaled (211275787341232809/500000000000000000:ℚ) (2851336991952,2856439656256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47091039899/34263296000:ℚ) (20065917521087,20129830324881), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (157941718910191113/250000000000000000:ℚ) (5122558428772,5127443399088), powerIntervalFromScaled (345776629378682809/500000000000000000:ℚ) (5843683033797,5848158051925)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18891264415147,18946216365097)⟩,⟨powerIntervalFromScaled (234572917770259183/500000000000000000:ℚ) (3320627291664,3325847640097), powerIntervalFromScaled (521503845328996209/1000000000000000000:ℚ) (3873926330185,3879164562767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072), powerIntervalFromScaled (269168563979/205579776000:ℚ) (18043727030508,18092421120564)⟩,⟨powerIntervalFromScaled (191202888025209183/500000000000000000:ℚ) (2465450772633,2470374676880), powerIntervalFromScaled (436124320875696209/1000000000000000000:ℚ) (2985718108540,2990864989400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20766351621867,20835759538883)⟩,⟨powerIntervalFromScaled (324698477572309183/500000000000000000:ℚ) (5332102496922,5336882404548), powerIntervalFromScaled (710458162707596209/1000000000000000000:ℚ) (6077820546142,6082134392416)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18891264415147,18946216365097), powerIntervalFromScaled (1017399767/755808000:ℚ) (19172799342721,19229869127618)⟩,⟨powerIntervalFromScaled (239606067498997831/500000000000000000:ℚ) (3424917332965,3430150488372), powerIntervalFromScaled (106535786828260161/200000000000000000:ℚ) (3995433751327,4000660225404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269168563979/205579776000:ℚ) (18043727030508,18092421120564), powerIntervalFromScaled (135607721147/102789888000:ℚ) (18345582874436,18396485180250)⟩,⟨powerIntervalFromScaled (197229198267047831/500000000000000000:ℚ) (2579448547406,2584433662158), powerIntervalFromScaled (89868107880900161/200000000000000000:ℚ) (3118417972954,3123600053150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20766351621867,20835759538883), powerIntervalFromScaled (1417836293/1007744000:ℚ) (21121470486911,21193706190036)⟩,⟨powerIntervalFromScaled (333360427834997831/500000000000000000:ℚ) (5540553992211,5545217745138), powerIntervalFromScaled (145812528076620161/200000000000000000:ℚ) (6311032102948,6315172643951)⟩⟩])

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19172799342721,19229869127618), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19456598738882,19515822642851)⟩,⟨powerIntervalFromScaled (97773669627608423/200000000000000000:ℚ) (3525903499016,3531144740923), powerIntervalFromScaled (543447456375742527/1000000000000000000:ℚ) (4113627281363,4118837264150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135607721147/102789888000:ℚ) (18345582874436,18396485180250), powerIntervalFromScaled (91087440203/68526592000:ℚ) (18650161905561,18703315504256)⟩,⟨powerIntervalFromScaled (81229340261908423/200000000000000000:ℚ) (2691530693760,2696568984035), powerIntervalFromScaled (462196742516242527/1000000000000000000:ℚ) (3249225056934,3254433953689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (21121470486911,21193706190036), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21479863656200,21554981081123)⟩,⟨powerIntervalFromScaled (136747092511408423/200000000000000000:ℚ) (5747706012603,5752243267316), powerIntervalFromScaled (747363300202942527/1000000000000000000:ℚ) (6543102389999,6547058290050)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165), powerIntervalFromScaled (71/128:ℚ) (2734679493156,2750843923110)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19456598738882,19515822642851), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19599348515980,19659663148834)⟩,⟨powerIntervalFromScaled (50775995552300841/100000000000000000:ℚ) (3726112059430,3731357257319), powerIntervalFromScaled (5393642228822357/10000000000000000:ℚ) (4068683303993,4073900135470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91087440203/68526592000:ℚ) (18650161905561,18703315504256), powerIntervalFromScaled (548571519533/411159552000:ℚ) (18803473833821,18857769317265)⟩,⟨powerIntervalFromScaled (42711627219090841/100000000000000000:ℚ) (2896314472596,2901432920756), powerIntervalFromScaled (4591748397253357/10000000000000000:ℚ) (3218327052266,3223530303157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21479863656200,21554981081123), powerIntervalFromScaled (97528261987/68526592000:ℚ) (21660289600871,21736868217295)⟩,⟨powerIntervalFromScaled (71008644725480841/100000000000000000:ℚ) (6073189120854,6077506281410), powerIntervalFromScaled (7470847297283357/10000000000000000:ℚ) (6539550196308,6543509011969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2734679493156,2750843923110), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19599348515980,19659663148834), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19742665492224,19804080000246)⟩,⟨powerIntervalFromScaled (512386228850994803/1000000000000000000:ℚ) (3775665784391,3780909562089), powerIntervalFromScaled (136082732065222759/250000000000000000:ℚ) (4123371966166,4128580371481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548571519533/411159552000:ℚ) (18803473833821,18857769317265), powerIntervalFromScaled (68827299731/51394944000:ℚ) (18957468016923,19012916255496)⟩,⟨powerIntervalFromScaled (432798760635094803/1000000000000000000:ℚ) (2952613222237,2957750025935), powerIntervalFromScaled (116303638446472759/250000000000000000:ℚ) (3280173422419,3285387554470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528261987/68526592000:ℚ) (21660289600871,21736868217295), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21841535913014,21919589330312)⟩,⟨powerIntervalFromScaled (718480337340094803/1000000000000000000:ℚ) (6178042746235,6182283648200), powerIntervalFromScaled (188970465316872759/250000000000000000:ℚ) (6652018255066,6655883432299)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (73/128:ℚ) (2907022271543,2923393184547)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19742665492224,19804080000246), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19886550026252,19949073580695)⟩,⟨powerIntervalFromScaled (516908423194219357/1000000000000000000:ℚ) (3824302554093,3829544036664), powerIntervalFromScaled (137298450732385317/250000000000000000:ℚ) (4177138572992,4182337686720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68827299731/51394944000:ℚ) (18957468016923,19012916255496), powerIntervalFromScaled (184221758721/137053184000:ℚ) (19112144937818,19168756835429)⟩,⟨powerIntervalFromScaled (438388675664119357/1000000000000000000:ℚ) (3008325141033,3013478602513), powerIntervalFromScaled (117790532100735317/250000000000000000:ℚ) (3341435661212,3346658933090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21841535913014,21919589330312), powerIntervalFromScaled (98271858029/68526592000:ℚ) (22023603185923,22103145055067)⟩,⟨powerIntervalFromScaled (726795465273219357/1000000000000000000:ℚ) (6282465502887,6286627941192), powerIntervalFromScaled (191150237591685317/250000000000000000:ℚ) (6764079916356,6767849100763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2907022271543,2923393184547), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19886550026252,19949073580695), powerIntervalFromScaled (35290205267/25697472000:ℚ) (20031002475738,20094644272769)⟩,⟨powerIntervalFromScaled (260663076221163413/500000000000000000:ℚ) (3872003784516,3877242159950), powerIntervalFromScaled (553952432737267433/1000000000000000000:ℚ) (4229963474847,4235152499434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (184221758721/137053184000:ℚ) (19112144937818,19168756835429), powerIntervalFromScaled (16315063367/12092928000:ℚ) (19267505078007,19325291572011)⟩,⟨powerIntervalFromScaled (221942821799463413/500000000000000000:ℚ) (3063427974857,3068596465295), powerIntervalFromScaled (477017162661467433/1000000000000000000:ℚ) (3402090633154,3407321377140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (22023603185923,22103145055067), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22206492011069,22287536024525)⟩,⟨powerIntervalFromScaled (367515734204713413/500000000000000000:ℚ) (6386433778522,6390515639361), powerIntervalFromScaled (773241607912867433/1000000000000000000:ℚ) (6875710723184,6879381655781)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (75/128:ℚ) (3085125576842,3101661028552)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (20031002475738,20094644272769), powerIntervalFromScaled (23604427199/17131648000:ℚ) (20176023197398,20240792458047)⟩,⟨powerIntervalFromScaled (65704879380627439/125000000000000000:ℚ) (3918751324441,3923985842421), powerIntervalFromScaled (279303204215650169/500000000000000000:ℚ) (4281827449415,4287005653974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16315063367/12092928000:ℚ) (19267505078007,19325291572011), powerIntervalFromScaled (556759032793/411159552000:ℚ) (19423548917549,19482520978666)⟩,⟨powerIntervalFromScaled (56161161908989939/125000000000000000:ℚ) (3117899962972,3123081921638), powerIntervalFromScaled (241389630246600169/500000000000000000:ℚ) (3462115685119,3467352306295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22206492011069,22287536024525), powerIntervalFromScaled (99015454071/68526592000:ℚ) (22390202978115,22472762869742)⟩,⟨powerIntervalFromScaled (92898498572264939/125000000000000000:ℚ) (6489924322656,6493923582860), powerIntervalFromScaled (390901724800400169/500000000000000000:ℚ) (6986886575842,6990457092461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3085125576842,3101661028552), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (20176023197398,20240792458047), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20321612546998,20387518517099)⟩,⟨powerIntervalFromScaled (529846693900113803/1000000000000000000:ℚ) (3964527449587,3969757420241), powerIntervalFromScaled (281577662767502251/500000000000000000:ℚ) (4332711695961,4337878415056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (556759032793/411159552000:ℚ) (19423548917549,19482520978666), powerIntervalFromScaled (46567159259/34263296000:ℚ) (19580276935070,19640445567303)⟩,⟨powerIntervalFromScaled (454599265915213803/1000000000000000000:ℚ) (3171719825809,3176913759211), powerIntervalFromScaled (244224015277702251/500000000000000000:ℚ) (3521488634747,3526729610159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (22390202978115,22472762869742), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22574736674925,22658826219870)⟩,⟨powerIntervalFromScaled (751264671971813803/1000000000000000000:ℚ) (6592914238631,6596828965023), powerIntervalFromScaled (395143047906052251/500000000000000000:ℚ) (7097583724183,7101051754868)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20321612546998,20387518517099), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20467770879353,20534822829499)⟩,⟨powerIntervalFromScaled (266974378122195199/500000000000000000:ℚ) (4009314857104,4014539649740), powerIntervalFromScaled (22703951369235339/40000000000000000:ℚ) (4382597829970,4387752462377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46567159259/34263296000:ℚ) (19580276935070,19640445567303), powerIntervalFromScaled (560852789423/411159552000:ℚ) (19737689607770,19799065848330)⟩,⟨powerIntervalFromScaled (229907597525795199/500000000000000000:ℚ) (3224866753503,3230071234501), powerIntervalFromScaled (19760923444559339/40000000000000000:ℚ) (3580187759565,3585431637358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22574736674925,22658826219870), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22760093687578,22845726702175)⟩,⟨powerIntervalFromScaled (379630584518545199/500000000000000000:ℚ) (6695380976000,6699209324739), powerIntervalFromScaled (31947566859939339/40000000000000000:ℚ) (7207778760274,7211142328658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20467770879353,20534822829499), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20614498548343,20682705773823)⟩,⟨powerIntervalFromScaled (537944853549295751/1000000000000000000:ℚ) (4053096660415,4058315702239), powerIntervalFromScaled (571936389247046993/1000000000000000000:ℚ) (4431467878099,4436609885549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (560852789423/411159552000:ℚ) (19737689607770,19799065848330), powerIntervalFromScaled (281449833869/205579776000:ℚ) (19895787411440,19958382330659)⟩,⟨powerIntervalFromScaled (464936726390995751/1000000000000000000:ℚ) (3277320395153,3282534062053), powerIntervalFromScaled (499504044930646993/1000000000000000000:ℚ) (3638191786762,3643437185295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22760093687578,22845726702175), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22946274600380,23033464942050)⟩,⟨powerIntervalFromScaled (767177134371795751/1000000000000000000:ℚ) (6797302323307,6801042539218), powerIntervalFromScaled (807012306069746993/1000000000000000000:ℚ) (7317448611403,7320705834077)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20614498548343,20682705773823), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20761795906909,20831167727661)⟩,⟨powerIntervalFromScaled (108366924284119779/200000000000000000:ℚ) (4095856384398,4101069159212), powerIntervalFromScaled (576167749748686741/1000000000000000000:ℚ) (4479304273449,4484433179355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281449833869/205579776000:ℚ) (19895787411440,19958382330659), powerIntervalFromScaled (188315515351/137053184000:ℚ) (20054570820463,20118395521721)⟩,⟨powerIntervalFromScaled (93992701546059779/200000000000000000:ℚ) (3329060848747,3334282404371), powerIntervalFromScaled (504890529154686741/1000000000000000000:ℚ) (3695479883582,3700725490520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22946274600380,23033464942050), powerIntervalFromScaled (20100529231/13705318400:ℚ) (23133279995876,23222041563026)⟩,⟨powerIntervalFromScaled (155002445324859779/200000000000000000:ℚ) (6898656401190,6902306817085), powerIntervalFromScaled (815255133285186741/1000000000000000000:ℚ) (7426570533407,7429719619271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20761795906909,20831167727661), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20909663307063,20980209067621)⟩,⟨powerIntervalFromScaled (272808849750279513/500000000000000000:ℚ) (4137577960862,4142784007750), powerIntervalFromScaled (2901462396164059/5000000000000000:ℚ) (4526089851135,4531205239303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188315515351/137053184000:ℚ) (20054570820463,20118395521721), powerIntervalFromScaled (35437089023/25697472000:ℚ) (20214040307828,20279105927469)⟩,⟨powerIntervalFromScaled (237447595427979513/500000000000000000:ℚ) (3380068651686,3385296862422), powerIntervalFromScaled (2550910826088059/5000000000000000:ℚ) (3752031648289,3757276219674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (23133279995876,23222041563026), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23321110454860,23411457186781)⟩,⟨powerIntervalFromScaled (391383054198629513/500000000000000000:ℚ) (6999421655828,7002980691809), powerIntervalFromScaled (4117086455744059/5000000000000000:ℚ) (7535122104310,7538161353914)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20909663307063,20980209067621), powerIntervalFromScaled (962806773/685265920:ℚ) (21058101099892,21129830169332)⟩,⟨powerIntervalFromScaled (274646865687494463/500000000000000000:ℚ) (4178245724344,4183444636338), powerIntervalFromScaled (292155097713697427/500000000000000000:ℚ) (4571807844143,4576909357461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35437089023/25697472000:ℚ) (20214040307828,20279105927469), powerIntervalFromScaled (569040302683/411159552000:ℚ) (20374196345137,20440514052396)⟩,⟨powerIntervalFromScaled (239865715725744463/500000000000000000:ℚ) (3430324771912,3435558466746), powerIntervalFromScaled (257689291866897427/500000000000000000:ℚ) (3807827101683,3813069460990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23321110454860,23411457186781), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23509766556391,23601712433161)⟩,⟨powerIntervalFromScaled (395219223077344463/500000000000000000:ℚ) (7099576852688,7103043015448), powerIntervalFromScaled (415749210905147427/500000000000000000:ℚ) (7643081218284,7646009023156)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (21058101099892,21129830169332), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21207109635567,21280031407455)⟩,⟨powerIntervalFromScaled (552862364482537611/1000000000000000000:ℚ) (4217844408169,4223035830904), powerIntervalFromScaled (588220520194024853/1000000000000000000:ℚ) (4616441879451,4621529218570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (569040302683/411159552000:ℚ) (20374196345137,20440514052396), powerIntervalFromScaled (95181196833/68526592000:ℚ) (20535039402617,20602620399538)⟩,⟨powerIntervalFromScaled (484471889007037611/1000000000000000000:ℚ) (3479810599547,3485048669076), powerIntervalFromScaled (520479419402324853/1000000000000000000:ℚ) (3862846679103,3868085716268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23509766556391,23601712433161), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23699248877799,23792807920184)⟩,⟨powerIntervalFromScaled (798028910132437611/1000000000000000000:ℚ) (7199101070565,7202472952670), powerIntervalFromScaled (839498171466924853/1000000000000000000:ℚ) (7750426079850,7753240921815)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21207109635567,21280031407455), powerIntervalFromScaled (72676250101/51394944000:ℚ) (21356689263342,21430813155683)⟩,⟨powerIntervalFromScaled (139080812507048589/250000000000000000:ℚ) (4256359140803,4261542771153), powerIntervalFromScaled (296011539716421373/500000000000000000:ℚ) (4659975974408,4665048896400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95181196833/68526592000:ℚ) (20535039402617,20602620399538), powerIntervalFromScaled (573134059313/411159552000:ℚ) (20696569949126,20765425470484)⟩,⟨powerIntervalFromScaled (122279056683298589/250000000000000000:ℚ) (3528507939062,3533749334487), powerIntervalFromScaled (262742155456471373/500000000000000000:ℚ) (3917071222900,3922305893338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23699248877799,23792807920184), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23889557994702,23984744264054)⟩,⟨powerIntervalFromScaled (201384293562848589/250000000000000000:ℚ) (7297973695897,7301249975063), powerIntervalFromScaled (423708095134971373/500000000000000000:ℚ) (7857135198355,7859835648842)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (21356689263342,21430813155683), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21506840331565,21582175786751)⟩,⟨powerIntervalFromScaled (279838021448911281/500000000000000000:ℚ) (4293775442444,4298951027145), powerIntervalFromScaled (595717502992649667/1000000000000000000:ℚ) (4702394533367,4707452850371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (573134059313/411159552000:ℚ) (20696569949126,20765425470484), powerIntervalFromScaled (143795234407/102789888000:ℚ) (20858788452161,20928929765391)⟩,⟨powerIntervalFromScaled (246832055738111281/500000000000000000:ℚ) (3576399001892,3581642733995), powerIntervalFromScaled (530392900856649667/1000000000000000000:ℚ) (3970481975371,3975711298976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23889557994702,23984744264054), powerIntervalFromScaled (5118081813/3426329600:ℚ) (24080694481011,24177522079178)⟩,⟨powerIntervalFromScaled (406481458016911281/500000000000000000:ℚ) (7396174417331,7399353855689), powerIntervalFromScaled (855252132235349667/1000000000000000000:ℚ) (7963187382717,7965772102053)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21506840331565,21582175786751), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21808858178235,21886645183579)⟩,⟨powerIntervalFromScaled (550983702465208739/1000000000000000000:ℚ) (4196983583106,4202179017559), powerIntervalFromScaled (61455597569668327/100000000000000000:ℚ) (4920555798014,4925530495527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143795234407/102789888000:ℚ) (20858788452161,20928929765391), powerIntervalFromScaled (289637347129/205579776000:ℚ) (21185291191063,21258038020575)⟩,⟨powerIntervalFromScaled (486178514524808739/1000000000000000000:ℚ) (3497680443061,3502919845133), powerIntervalFromScaled (55169525939628327/100000000000000000:ℚ) (4204880957742,4210074890798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (24080694481011,24177522079178), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24465451849054,24565604571867)⟩,⟨powerIntervalFromScaled (808369117409808739/1000000000000000000:ℚ) (7335375799673,7338615415105), powerIntervalFromScaled (88245191452548327/100000000000000000:ℚ) (8334747399018,8336910959829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21808858178235,21886645183579), powerIntervalFromScaled (9230075677/6424368000:ℚ) (22113165944389,22193442560827)⟩,⟨powerIntervalFromScaled (556812762651882697/1000000000000000000:ℚ) (4261815572748,4266998058884), powerIntervalFromScaled (621517302562532937/1000000000000000000:ℚ) (5001953234798,5006893170638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289637347129/205579776000:ℚ) (21185291191063,21258038020575), powerIntervalFromScaled (24307018787/17131648000:ℚ) (21514551332457,21589949137949)⟩,⟨powerIntervalFromScaled (494456063934682697/1000000000000000000:ℚ) (3584759248330,3590003294307), powerIntervalFromScaled (561167960274732937/1000000000000000000:ℚ) (4310457824236,4315629671757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24465451849054,24565604571867), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24853525539588,24957060277912)⟩,⟨powerIntervalFromScaled (822472129733782697/1000000000000000000:ℚ) (7522526789959,7525578898715), powerIntervalFromScaled (897879074271032937/1000000000000000000:ℚ) (8547835148160,8549746469715)⟩⟩])

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (22113165944389,22193442560827), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22419766384643,22502570866377)⟩,⟨powerIntervalFromScaled (112440525012181309/200000000000000000:ℚ) (4322039182257,4327208381215), powerIntervalFromScaled (628040466116869573/1000000000000000000:ℚ) (5078606154915,5083511629816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24307018787/17131648000:ℚ) (21514551332457,21589949137949), powerIntervalFromScaled (293731103759/205579776000:ℚ) (21846572568284,21924667067976)⟩,⟨powerIntervalFromScaled (100468232773541309/200000000000000000:ℚ) (3668331070717,3673576737854), powerIntervalFromScaled (570250086276769573/1000000000000000000:ℚ) (4412448800599,4417595813108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24853525539588,24957060277912), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25244920083728,25351894048902)⟩,⟨powerIntervalFromScaled (167247716916161309/200000000000000000:ℚ) (7706630576837,7709491763652), powerIntervalFromScaled (912972784369369573/1000000000000000000:ℚ) (8757941637027,8759596844582)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22419766384643,22502570866377), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22728662239572,22814033033273)⟩,⟨powerIntervalFromScaled (2835753528968019/5000000000000000:ℚ) (4377559199800,4382715089873), powerIntervalFromScaled (634122665967804853/1000000000000000000:ℚ) (5150405697108,5155277397890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293731103759/205579776000:ℚ) (21846572568284,21924667067976), powerIntervalFromScaled (147888991037/102789888000:ℚ) (22181358569557,22262195739002)⟩,⟨powerIntervalFromScaled (2549156620788519/5000000000000000:ℚ) (3748273879949,3753518558018), powerIntervalFromScaled (578938936540704853/1000000000000000000:ℚ) (4510720224488,4515840129729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25244920083728,25351894048902), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25639639986380,25750110708710)⟩,⟨powerIntervalFromScaled (4248330378510519/5000000000000000:ℚ) (7887539671907,7890207150156), powerIntervalFromScaled (927730433511504853/1000000000000000000:ℚ) (8964909603050,8966305507385)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22728662239572,22814033033273), powerIntervalFromScaled (37618915897/25697472000:ℚ) (23039856235874,23127831979887)⟩,⟨powerIntervalFromScaled (71456808821121023/125000000000000000:ℚ) (4428286455125,4433429307910), powerIntervalFromScaled (639761156012965429/1000000000000000000:ℚ) (5217248845946,5222087822291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147888991037/102789888000:ℚ) (22181358569557,22262195739002), powerIntervalFromScaled (99274953463/68526592000:ℚ) (22518912986627,22602539057531)⟩,⟨powerIntervalFromScaled (64615512945933523/125000000000000000:ℚ) (3824471537712,3829713010766), powerIntervalFromScaled (587231863777365429/1000000000000000000:ℚ) (4605144117433,4610235102666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25639639986380,25750110708710), powerIntervalFromScaled (10607961647/6852659200:ℚ) (26037689726586,26151715053855)⟩,⟨powerIntervalFromScaled (107844030656221023/125000000000000000:ℚ) (8065110906712,8067582505553), powerIntervalFromScaled (942149463409765429/1000000000000000000:ℚ) (9168586033023,9169720118161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (23039856235874,23127831979887), powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085)⟩,⟨powerIntervalFromScaled (143927858187140771/250000000000000000:ℚ) (4474137775171,4479268131283), powerIntervalFromScaled (644953242243226843/1000000000000000000:ℚ) (5279038381037,5283846021830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99274953463/68526592000:ℚ) (22518912986627,22602539057531), powerIntervalFromScaled (18741983669/12848736000:ℚ) (22859239449437,22945700908503)⟩,⟨powerIntervalFromScaled (130904276955965771/250000000000000000:ℚ) (3896813662357,3902050090087), powerIntervalFromScaled (595126272085026843/1000000000000000000:ℚ) (4695598054591,4700658748464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (26037689726586,26151715053855), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839)⟩,⟨powerIntervalFromScaled (218873695454940771/250000000000000000:ℚ) (8239205316041,8241479467311), powerIntervalFromScaled (956227366618626843/1000000000000000000:ℚ) (9368822050455,9369692461127)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085), powerIntervalFromScaled (38084658023/25697472000:ℚ) (23669149490926,23762451813390)⟩,⟨powerIntervalFromScaled (579319151479843383/1000000000000000000:ℚ) (4515035951672,4520154596060), powerIntervalFromScaled (81212035085296549/125000000000000000:ℚ) (5335682836979,5340460846225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18741983669/12848736000:ℚ) (22859239449437,22945700908503), powerIntervalFromScaled (301918617019/205579776000:ℚ) (23202341567782,23291685155553)⟩,⟨powerIntervalFromScaled (529907987771143383/1000000000000000000:ℚ) (3965195510848,3970425409541), powerIntervalFromScaled (75327451862334049/125000000000000000:ℚ) (4781965049838,4786994503877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26843796508444,26965105851495)⟩,⟨powerIntervalFromScaled (887891418611943383/1000000000000000000:ℚ) (8409688031092,8411763755986), powerIntervalFromScaled (121245210561609049/125000000000000000:ℚ) (9565472812212,9566078341073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (38084658023/25697472000:ℚ) (23669149490926,23762451813390), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23987254135069,24083278465135)⟩,⟨powerIntervalFromScaled (72809403743399653/125000000000000000:ℚ) (4550909720271,4556017657114), powerIntervalFromScaled (653987675446414823/1000000000000000000:ℚ) (5387096473446,5391846845776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (301918617019/205579776000:ℚ) (23202341567782,23291685155553), powerIntervalFromScaled (50660915889/34263296000:ℚ) (23548222931551,23640495641275)⟩,⟨powerIntervalFromScaled (66974304704099653/125000000000000000:ℚ) (4029517876367,4034740099494), powerIntervalFromScaled (609709393060414823/1000000000000000000:ℚ) (4864133454804,4869131124521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26843796508444,26965105851495), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27251862381769,27376901763315)⟩,⟨powerIntervalFromScaled (112492491462374653/125000000000000000:ℚ) (8576428181656,8578305077179), powerIntervalFromScaled (983350005264414823/1000000000000000000:ℚ) (9758397413521,9758737488135)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23987254135069,24083278465135), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24630392820312,24731979545280)⟩,⟨powerIntervalFromScaled (555381733555041411/1000000000000000000:ℚ) (4245870537620,4251056339430), powerIntervalFromScaled (690377488784004101/1000000000000000000:ℚ) (5829216606543,5833701150050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50660915889/34263296000:ℚ) (23548222931551,23640495641275), powerIntervalFromScaled (77014812991/51394944000:ℚ) (24248337656853,24346610595443)⟩,⟨powerIntervalFromScaled (511478613203241411/1000000000000000000:ℚ) (3765927803680,3771171934011), powerIntervalFromScaled (651840593800304101/1000000000000000000:ℚ) (5361353751127,5366118048985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27251862381769,27376901763315), powerIntervalFromScaled (2744939917/1713164800:ℚ) (28078040987506,28210718065674)⟩,⟨powerIntervalFromScaled (881842558225041411/1000000000000000000:ℚ) (8326365338651,8328538664380), powerIntervalFromScaled (1038251340823404101/1000000000000000000:ℚ) (10561186896592,10562009769506)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24630392820312,24731979545280), powerIntervalFromScaled (6541502223/4282912000:ℚ) (25282788367341,25390096575312)⟩,⟨powerIntervalFromScaled (558032721653695951/1000000000000000000:ℚ) (4275423575167,4280603164373), powerIntervalFromScaled (348575207331770529/500000000000000000:ℚ) (5912703135236,5917132007380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77014812991/51394944000:ℚ) (24248337656853,24346610595443), powerIntervalFromScaled (9180970841/6046464000:ℚ) (24959611955526,25064076100554)⟩,⟨powerIntervalFromScaled (519827205307795951/1000000000000000000:ℚ) (3855797860065,3861037385542), powerIntervalFromScaled (332274183593870529/500000000000000000:ℚ) (5514276143958,5518955163681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (28078040987506,28210718065674), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28917644315829,29058197978339)⟩,⟨powerIntervalFromScaled (902797538373095951/1000000000000000000:ℚ) (8616125073523,8617953949133), powerIntervalFromScaled (531980277483120529/500000000000000000:ℚ) (10943705648727,10945113982057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (25282788367341,25390096575312), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25944461795768,26057652062733)⟩,⟨powerIntervalFromScaled (558830618096490937/1000000000000000000:ℚ) (4284331043631,4289508703152), powerIntervalFromScaled (175519544497850219/250000000000000000:ℚ) (5973678639313,5978065789072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9180970841/6046464000:ℚ) (24959611955526,25064076100554), powerIntervalFromScaled (13176948551/8565824000:ℚ) (25682073854413,25792922165397)⟩,⟨powerIntervalFromScaled (526512976914990937/1000000000000000000:ℚ) (3928245428462,3933479065640), powerIntervalFromScaled (168901297064450219/250000000000000000:ℚ) (5648422985727,5653022218786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28917644315829,29058197978339), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29770706728406,29919378317585)⟩,⟨powerIntervalFromScaled (922316212945290937/1000000000000000000:ℚ) (8888802189552,8890294245238), powerIntervalFromScaled (272062700869150219/250000000000000000:ℚ) (11308994552631,11310979824863)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25944461795768,26057652062733), powerIntervalFromScaled (3387186643/2141456000:ℚ) (27295725374101,27421167380861)⟩,⟨powerIntervalFromScaled (487701777217858111/1000000000000000000:ℚ) (3513654532659,3518895015759), powerIntervalFromScaled (773791780800561673/1000000000000000000:ℚ) (6882837918640,6886502490164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13176948551/8565824000:ℚ) (25682073854413,25792922165397), powerIntervalFromScaled (81108569621/51394944000:ℚ) (27160671086223,27284874450574)⟩,⟨powerIntervalFromScaled (461462983082358111/1000000000000000000:ℚ) (3241714092698,3246921655682), powerIntervalFromScaled (760162487771861673/1000000000000000000:ℚ) (6706961460663,6710779906199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29770706728406,29919378317585), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31517344411847,31682985592442)⟩,⟨powerIntervalFromScaled (870326270481658111/1000000000000000000:ℚ) (8168450269138,8170805304464), powerIntervalFromScaled (1199973601958661673/1000000000000000000:ℚ) (13036434441600,13041367994743)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (27295725374101,27421167380861), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (237096268704937231/500000000000000000:ℚ) (3372786349000,3378013677110), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81108569621/51394944000:ℚ) (27160671086223,27284874450574), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (230343554311037231/500000000000000000:ℚ) (3233777957271,3238984084035), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31517344411847,31682985592442), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (448177220592237231/500000000000000000:ℚ) (8526701146145,8528637825590), powerIntervalFromScaled (311017484095844103/250000000000000000:ℚ) (13739029809522,13745258788908)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T24Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T24Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T24Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T24Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T24Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T24Pack4Fast.wy smallRowParametersB9T24Pack4Fast.wz smallRowParametersB9T24Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T25Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(6742091273129/8000000000000:ℚ),(6464091273129/8000000000000:ℚ),(-237793/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (890948762532996209/1000000000000000000:ℚ) (8451901590027,8453927418506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (51477517/151161600:ℚ) (934947970472,945073709884)⟩,⟨powerIntervalFromScaled (196511938135916113/250000000000000000:ℚ) (7042205851645,7045725462065), powerIntervalFromScaled (219771906980037687/250000000000000000:ℚ) (8288502641852,8290719926969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1264494544942,1276436327515)⟩,⟨powerIntervalFromScaled (188227872695141113/250000000000000000:ℚ) (6613975969434,6617873125134), powerIntervalFromScaled (211787890784262687/250000000000000000:ℚ) (7853561503701,7856265818707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417)⟩,⟨powerIntervalFromScaled (175563136397591113/250000000000000000:ℚ) (5975839831360,5980225486011), powerIntervalFromScaled (202053543102262687/250000000000000000:ℚ) (7333327857051,7336569487034)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (934947970472,945073709884), powerIntervalFromScaled (837540147/2141456000:ℚ) (1267804393461,1279762227356)⟩,⟨powerIntervalFromScaled (163048251931718619/200000000000000000:ℚ) (7426386443639,7429535713862), powerIntervalFromScaled (112982620578440071/125000000000000000:ℚ) (8630912490865,8632723412059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1264494544942,1276436327515), powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547)⟩,⟨powerIntervalFromScaled (156489270787898619/200000000000000000:ℚ) (6995257252253,6998820105879), powerIntervalFromScaled (108863288397565071/125000000000000000:ℚ) (8176381227797,8178727240070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417), powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195)⟩,⟨powerIntervalFromScaled (143727967134938619/200000000000000000:ℚ) (6180040586458,6184280010684), powerIntervalFromScaled (102556439768265071/125000000000000000:ℚ) (7495622087949,7498701564376)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1267804393461,1279762227356), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1455115162690,1467919967939)⟩,⟨powerIntervalFromScaled (849279118750678621/1000000000000000000:ℚ) (7882307797187,7884980961062), powerIntervalFromScaled (893281953639162577/1000000000000000000:ℚ) (8484161120664,8486148616030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1775006293819,1789009410575)⟩,⟨powerIntervalFromScaled (817170174487078621/1000000000000000000:ℚ) (7451995021103,7455118582922), powerIntervalFromScaled (860627476226862577/1000000000000000000:ℚ) (8036194909923,8038698788668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509)⟩,⟨powerIntervalFromScaled (746168333093678621/1000000000000000000:ℚ) (6527869024744,6531837408832), powerIntervalFromScaled (797011107758162577/1000000000000000000:ℚ) (7185730708571,7189115371092)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1455115162690,1467919967939), powerIntervalFromScaled (7349973113/17131648000:ℚ) (1554069858978,1567276678964)⟩,⟨powerIntervalFromScaled (86217927557151873/100000000000000000:ℚ) (8057310152566,8059790474208), powerIntervalFromScaled (221255251321552863/250000000000000000:ℚ) (8370115832780,8372238058166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1775006293819,1789009410575), powerIntervalFromScaled (15987314903/34263296000:ℚ) (1869313148330,1883616980159)⟩,⟨powerIntervalFromScaled (83054524545201873/100000000000000000:ℚ) (7630322320057,7633263409474), powerIntervalFromScaled (213257973043327863/250000000000000000:ℚ) (7933093261167,7935711026661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768)⟩,⟨powerIntervalFromScaled (75578863809111873/100000000000000000:ℚ) (6650823283025,6654689469476), powerIntervalFromScaled (195551774062952863/250000000000000000:ℚ) (6992141727067,6995707434489)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (7349973113/17131648000:ℚ) (1554069858978,1567276678964), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1656585923675,1670178905397)⟩,⟨powerIntervalFromScaled (431212945667256591/500000000000000000:ℚ) (8060667437964,8063144006808), powerIntervalFromScaled (88501405881883903/100000000000000000:ℚ) (8370020138125,8372142475638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15987314903/34263296000:ℚ) (1869313148330,1883616980159), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735)⟩,⟨powerIntervalFromScaled (415677919800356591/500000000000000000:ℚ) (7641172235768,7644102030200), powerIntervalFromScaled (85348972988363903/100000000000000000:ℚ) (7939296073332,7941907040833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607)⟩,⟨powerIntervalFromScaled (376369550106756591/500000000000000000:ℚ) (6611770220646,6615669220967), powerIntervalFromScaled (77890198182603903/100000000000000000:ℚ) (6949148301163,6952753188021)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1656585923675,1670178905397), powerIntervalFromScaled (23349223213/51394944000:ℚ) (1762684101652,1776646264314)⟩,⟨powerIntervalFromScaled (215433855593694511/250000000000000000:ℚ) (8051268894754,8053755964345), powerIntervalFromScaled (884075019612879907/1000000000000000000:ℚ) (8357087075320,8359224552333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735), powerIntervalFromScaled (3346182189/6852659200:ℚ) (2065946109730,2080808361003)⟩,⟨powerIntervalFromScaled (207829803176469511/250000000000000000:ℚ) (7640681875427,7643612180807), powerIntervalFromScaled (853104713312179907/1000000000000000000:ℚ) (7934079744587,7936696429403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524)⟩,⟨powerIntervalFromScaled (187184128488444511/250000000000000000:ℚ) (6560621770635,6564563250794), powerIntervalFromScaled (774647517588679907/1000000000000000000:ℚ) (6893928129917,6897582782459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (23349223213/51394944000:ℚ) (1762684101652,1776646264314), powerIntervalFromScaled (159992501/342632960:ℚ) (1872384668004,1886697923067)⟩,⟨powerIntervalFromScaled (430055655389054619/500000000000000000:ℚ) (8029175327558,8031687020182), powerIntervalFromScaled (220551923391940939/250000000000000000:ℚ) (8331387676212,8333555152468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/6852659200:ℚ) (2065946109730,2080808361003), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2168296596637,2183415205604)⟩,⟨powerIntervalFromScaled (415219791262204619/500000000000000000:ℚ) (7628908363129,7631850922887), powerIntervalFromScaled (212970373189990939/250000000000000000:ℚ) (7917514291244,7920149100110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788)⟩,⟨powerIntervalFromScaled (371892322103004619/500000000000000000:ℚ) (6497515180275,6501508288911), powerIntervalFromScaled (192361965755590939/250000000000000000:ℚ) (6826627859983,6830342313176)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1872384668004,1886697923067), powerIntervalFromScaled (24648527087/51394944000:ℚ) (1985707451334,2000352621692)⟩,⟨powerIntervalFromScaled (53597328947036801/62500000000000000:ℚ) (7994469919752,7997020116355), powerIntervalFromScaled (21985404670625857/25000000000000000:ℚ) (8293015386684,8295227445309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2168296596637,2183415205604), powerIntervalFromScaled (17474506987/34263296000:ℚ) (2273352313669,2288711163568)⟩,⟨powerIntervalFromScaled (51795088060311801/62500000000000000:ℚ) (7605927693350,7608894097832), powerIntervalFromScaled (21245624849043357/25000000000000000:ℚ) (7889688651002,7892353792464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3180446075724,3197050192254)⟩,⟨powerIntervalFromScaled (46117969131024301/62500000000000000:ℚ) (6422612050067,6426665304829), powerIntervalFromScaled (19082686547233357/25000000000000000:ℚ) (6747418373875,6751201999028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (24648527087/51394944000:ℚ) (1985707451334,2000352621692), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2102671855288,2117628693630)⟩,⟨powerIntervalFromScaled (2668991469344031/3125000000000000:ℚ) (7947258330044,7949860561173), powerIntervalFromScaled (875704929401515623/1000000000000000000:ℚ) (8242086205051,8244357044643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/34263296000:ℚ) (2273352313669,2288711163568), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264)⟩,⟨powerIntervalFromScaled (1290889710822953/1562500000000000:ℚ) (7571834770055,7574836367159), powerIntervalFromScaled (846940443168015623/1000000000000000000:ℚ) (7850710769656,7853418165728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3180446075724,3197050192254), powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459)⟩,⟨powerIntervalFromScaled (4569058659419937/6250000000000000:ℚ) (6336098634994,6340219809939), powerIntervalFromScaled (756231066962515623/1000000000000000000:ℚ) (6656495111794,6660356505362)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2102671855288,2117628693630), powerIntervalFromScaled (8649276987/17131648000:ℚ) (2223296878512,2238544084930)⟩,⟨powerIntervalFromScaled (424837814922373787/500000000000000000:ℚ) (7887668863033,7890336200824), powerIntervalFromScaled (871078703392437787/1000000000000000000:ℚ) (8178738901015,8181082228851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264), powerIntervalFromScaled (18218103029/34263296000:ℚ) (2491625887751,2507414276869)⟩,⟨powerIntervalFromScaled (411394305325423787/500000000000000000:ℚ) (7526743510297,7529791317344), powerIntervalFromScaled (843233396676037787/1000000000000000000:ℚ) (7800707759524,7803468958646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3485813320366,3502551752064)⟩,⟨powerIntervalFromScaled (361637431565673787/500000000000000000:ℚ) (6238186235205,6242382249304), powerIntervalFromScaled (748223769226537787/1000000000000000000:ℚ) (6554078485540,6558025359162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (8649276987/17131648000:ℚ) (2223296878512,2238544084930), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2347601133197,2363116372078)⟩,⟨powerIntervalFromScaled (844356974913414749/1000000000000000000:ℚ) (7815852720673,7818597671905), powerIntervalFromScaled (216385669200160907/250000000000000000:ℚ) (8103135325047,8105564251426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/34263296000:ℚ) (2491625887751,2507414276869), powerIntervalFromScaled (371798021/685265920:ℚ) (2604866484793,2620842897411)⟩,⟨powerIntervalFromScaled (818584322380114749/1000000000000000000:ℚ) (7470787018800,7473891635652), powerIntervalFromScaled (209677443969185907/250000000000000000:ℚ) (7739826139176,7742652230495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3485813320366,3502551752064), powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681)⟩,⟨powerIntervalFromScaled (714568842853114749/1000000000000000000:ℚ) (6129111684882,6133388491701), powerIntervalFromScaled (184822758153810907/250000000000000000:ℚ) (6440414395248,6444453467118)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2347601133197,2363116372078), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2607319955762,2623300190441)⟩,⟨powerIntervalFromScaled (103116570608254791/125000000000000000:ℚ) (7555328569030,7558347126314), powerIntervalFromScaled (864564250532673797/1000000000000000000:ℚ) (8089796205815,8092240130845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2604866484793,2620842897411), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129)⟩,⟨powerIntervalFromScaled (100208990362154791/125000000000000000:ℚ) (7247021305392,7250347091744), powerIntervalFromScaled (838837715373073797/1000000000000000000:ℚ) (7741545970401,7744370237925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308)⟩,⟨powerIntervalFromScaled (86040910322417291/125000000000000000:ℚ) (5804018206388,5808519219559), powerIntervalFromScaled (734900541837073797/1000000000000000000:ℚ) (6384776829357,6388859993366)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2607319955762,2623300190441), powerIntervalFromScaled (762384863/1284873600:ℚ) (3171688224942,3188286580810)⟩,⟨powerIntervalFromScaled (97502109391523919/125000000000000000:ℚ) (6963641708992,6967233430361), powerIntervalFromScaled (106916629580432871/125000000000000000:ℚ) (7964284671406,7966868182754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329)⟩,⟨powerIntervalFromScaled (95366407447536419/125000000000000000:ℚ) (6742574896442,6746362708509), powerIntervalFromScaled (104012994422795371/125000000000000000:ℚ) (7651190157270,7654109503367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105)⟩,⟨powerIntervalFromScaled (78701785787836419/125000000000000000:ℚ) (5097154572956,5102051460463), powerIntervalFromScaled (89850026813407871/125000000000000000:ℚ) (6182049659761,6186287597012)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3171688224942,3188286580810), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (405260588753012769/500000000000000000:ℚ) (7363838583905,7367050116471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (396722423606712769/500000000000000000:ℚ) (7138944059189,7142373164748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (330038590382312769/500000000000000000:ℚ) (5460317278608,5465027087133)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321)⟩,⟨powerIntervalFromScaled (3400605292679/10000000000000:ℚ) (2078045057341,2082702500400), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008)⟩,⟨powerIntervalFromScaled (492603150499/1250000000000:ℚ) (2575869046511,2580852350191), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821)⟩,⟨powerIntervalFromScaled (1028154223179/10000000000000:ℚ) (363867540857,365589604536), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147013379264983887/250000000000000000:ℚ) (4614532860509,4619620818492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (87026612879184377/1000000000000000000:ℚ) (285413787561,286863804577), powerIntervalFromScaled (160563592507383887/250000000000000000:ℚ) (5246891410965,5251715483876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87516188344433887/250000000000000000:ℚ) (2167688948636,2172416568092)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (453519761/377904000:ℚ) (14910089507311,14937310126453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150488547246620487/500000000000000000:ℚ) (1739485702096,1743826179436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856)⟩,⟨powerIntervalFromScaled (68375303795103791/1000000000000000000:ℚ) (200858309275,201979841729), powerIntervalFromScaled (218465612776320487/500000000000000000:ℚ) (2993768011565,2998917263526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452231979237796209/1000000000000000000:ℚ) (3147690234893,3152878983956)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14910089507311,14937310126453), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16320387273761,16356931392213)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (133064104440517303/1000000000000000000:ℚ) (529771670391,531994063461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14154505568148,14176979798497)⟩,⟨powerIntervalFromScaled (55487420828052573/500000000000000000:ℚ) (406681111276,408541035989), powerIntervalFromScaled (320907200474817303/1000000000000000000:ℚ) (1909773909239,1914284531284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173)⟩,⟨powerIntervalFromScaled (196290611776482697/1000000000000000000:ℚ) (933302869272,936462138512), powerIntervalFromScaled (227351492055747427/500000000000000000:ℚ) (3172773946241,3177968101112)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16320387273761,16356931392213), powerIntervalFromScaled (32788299559/25697472000:ℚ) (17051571050371,17093172833738)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87100662852969573/1000000000000000000:ℚ) (285767604559,287218912076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14154505568148,14176979798497), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14734881908434,14760985913593)⟩,⟨powerIntervalFromScaled (146118029161530427/1000000000000000000:ℚ) (607141638769,609570185992), powerIntervalFromScaled (1296876879279481/5000000000000000:ℚ) (1400607015777,1404535490519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912)⟩,⟨powerIntervalFromScaled (1511928802269519/5000000000000000:ℚ) (1751357197750,1755710281970), powerIntervalFromScaled (442862313370369573/1000000000000000000:ℚ) (3053146150001,3058311944110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (32788299559/25697472000:ℚ) (17051571050371,17093172833738), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (111690913564165429/1000000000000000000:ℚ) (410509105324,412381031918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14734881908434,14760985913593), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883)⟩,⟨powerIntervalFromScaled (137234613287434571/1000000000000000000:ℚ) (554129733436,556418666930), powerIntervalFromScaled (63696499998859229/250000000000000000:ℚ) (1364654930478,1368533273441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268)⟩,⟨powerIntervalFromScaled (82502248597840771/250000000000000000:ℚ) (1989182057515,1993764491587), powerIntervalFromScaled (475562262951065429/1000000000000000000:ℚ) (3386986743359,3392215771866)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17800200068059,17847129555399), powerIntervalFromScaled (34087603433/25697472000:ℚ) (18566339483276,18618871211378)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16917277560146549/125000000000000000:ℚ) (543011216480,545269970768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15933761178853,15967691427943)⟩,⟨powerIntervalFromScaled (16222469732790951/125000000000000000:ℚ) (510832630042,513002183806), powerIntervalFromScaled (31455557391912847/125000000000000000:ℚ) (1340214462723,1344057956188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673)⟩,⟨powerIntervalFromScaled (44586025520312153/125000000000000000:ℚ) (2227688101884,2232459723475), powerIntervalFromScaled (63418690601334049/125000000000000000:ℚ) (3721725705039,3726970983583)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (34087603433/25697472000:ℚ) (18566339483276,18618871211378), powerIntervalFromScaled (22941619601/17131648000:ℚ) (18955995672145,19011432861856)⟩,⟨powerIntervalFromScaled (5385731068056523/125000000000000000:ℚ) (102504555493,103175759246), powerIntervalFromScaled (118322820441604101/1000000000000000000:ℚ) (446490401187,448472708379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15933761178853,15967691427943), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16241455609271,16277462639638)⟩,⟨powerIntervalFromScaled (155074201780195899/1000000000000000000:ℚ) (662098970422,664665272328), powerIntervalFromScaled (27521497737230977/125000000000000000:ℚ) (1103197831812,1106668452633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22687331457396,22772357748383)⟩,⟨powerIntervalFromScaled (51525486122656523/125000000000000000:ℚ) (2750199370972,2755262824579), powerIntervalFromScaled (494415309094304101/1000000000000000000:ℚ) (3584328870513,3589572901011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (22941619601/17131648000:ℚ) (18955995672145,19011432861856), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19350053434915,19408466381391)⟩,⟨powerIntervalFromScaled (52255887262641411/1000000000000000000:ℚ) (135771571662,136605888329), powerIntervalFromScaled (128854063636331581/1000000000000000000:ℚ) (505533835829,507688428072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16241455609271,16277462639638), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535)⟩,⟨powerIntervalFromScaled (152944255849268419/1000000000000000000:ℚ) (648894193540,651428012767), powerIntervalFromScaled (219198119024758589/1000000000000000000:ℚ) (1096097206857,1099555606242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22687331457396,22772357748383), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473)⟩,⟨powerIntervalFromScaled (425389465787741411/1000000000000000000:ℚ) (2879273732121,2884386318198), powerIntervalFromScaled (509035135444531581/1000000000000000000:ℚ) (3739750487823,3744995387969)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19350053434915,19408466381391), powerIntervalFromScaled (70124162677/51394944000:ℚ) (19748520635673,19809980180564)⟩,⟨powerIntervalFromScaled (61176343648774201/1000000000000000000:ℚ) (170809516453,171802931444), powerIntervalFromScaled (69569387594370529/500000000000000000:ℚ) (565364612776,567683717555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16866451285699,16906758700155)⟩,⟨powerIntervalFromScaled (75591686426079471/500000000000000000:ℚ) (638040631282,640547464554), powerIntervalFromScaled (218593944331925799/1000000000000000000:ℚ) (1091699281787,1095150078663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503)⟩,⟨powerIntervalFromScaled (438332375818574201/1000000000000000000:ℚ) (3007762402721,3012915703342), powerIntervalFromScaled (261707887891320529/500000000000000000:ℚ) (3894631348817,3899867956918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (70124162677/51394944000:ℚ) (19748520635673,19809980180564), powerIntervalFromScaled (11795635769/8565824000:ℚ) (20151405079159,20215982607270)⟩,⟨powerIntervalFromScaled (69845503189795951/1000000000000000000:ℚ) (207179980864,208327612671), powerIntervalFromScaled (37293771776022793/250000000000000000:ℚ) (625732445449,628208356653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16866451285699,16906758700155), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310)⟩,⟨powerIntervalFromScaled (37448424072977207/250000000000000000:ℚ) (629515703670,632001156121), powerIntervalFromScaled (218361431807604049/1000000000000000000:ℚ) (1090008247875,1093456114806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503), powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887)⟩,⟨powerIntervalFromScaled (451030854213995951/1000000000000000000:ℚ) (3135519916477,3140705940201), powerIntervalFromScaled (134388827441447793/250000000000000000:ℚ) (4048822210483,4054041843562)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (20151405079159,20215982607270), powerIntervalFromScaled (71423466551/51394944000:ℚ) (20558714511765,20626481947762)⟩,⟨powerIntervalFromScaled (2445677605497643/31250000000000000:ℚ) (244523443200,245819876753), powerIntervalFromScaled (39740291623575219/250000000000000000:ℚ) (686410240168,689035367339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17504290995721,17549096960704)⟩,⟨powerIntervalFromScaled (37194333052874781/250000000000000000:ℚ) (623303655907,625773424577), powerIntervalFromScaled (6828203786514857/31250000000000000:ℚ) (1091034274757,1094483919864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716)⟩,⟨powerIntervalFromScaled (3620962257265817/7812500000000000:ℚ) (3262406415615,3267617593287), powerIntervalFromScaled (137862963247425219/250000000000000000:ℚ) (4202178933296,4207373382422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (71423466551/51394944000:ℚ) (20558714511765,20626481947762), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20970456622497,21041486427660)⟩,⟨powerIntervalFromScaled (86423232538890937/1000000000000000000:ℚ) (282535913948,283975410923), powerIntervalFromScaled (168495214287843821/1000000000000000000:ℚ) (747190273146,749957177368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17504290995721,17549096960704), powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505)⟩,⟨powerIntervalFromScaled (148136350527656179/1000000000000000000:ℚ) (619395900590,621855757949), powerIntervalFromScaled (219019119065509063/1000000000000000000:ℚ) (1094793647659,1098249796267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716), powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572)⟩,⟨powerIntervalFromScaled (475687619556190937/1000000000000000000:ℚ) (3388287290315,3393516470307), powerIntervalFromScaled (565103555679043821/1000000000000000000:ℚ) (4354562181675,4359723706869)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20970456622497,21041486427660), powerIntervalFromScaled (144795888913/102789888000:ℚ) (21177992319516,21250680649059)⟩,⟨powerIntervalFromScaled (13881321793578871/125000000000000000:ℚ) (407085433009,408946627813), powerIntervalFromScaled (156743107620361673/1000000000000000000:ℚ) (672503572590,675095203608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505), powerIntervalFromScaled (89603323061/68526592000:ℚ) (17991124620093,18039436264675)⟩,⟨powerIntervalFromScaled (164381330818038327/1000000000000000000:ℚ) (720765962611,723472131844), powerIntervalFromScaled (25398881828496129/125000000000000000:ℚ) (981475087633,984726803452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572), powerIntervalFromScaled (156566116817/102789888000:ℚ) (25131405544364,25237379147654)⟩,⟨powerIntervalFromScaled (63045572724091371/125000000000000000:ℚ) (3689873805445,3695119448167), powerIntervalFromScaled (555412957479861673/1000000000000000000:ℚ) (4246218245707,4251403976122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (144795888913/102789888000:ℚ) (21177992319516,21250680649059), powerIntervalFromScaled (57037467/40309760:ℚ) (21386639043919,21461004212947)⟩,⟨powerIntervalFromScaled (115082098450402219/1000000000000000000:ℚ) (428789555400,430718101019), powerIntervalFromScaled (80587239699766451/500000000000000000:ℚ) (700375757774,703034117845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89603323061/68526592000:ℚ) (17991124620093,18039436264675), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18155016170751,18204521709914)⟩,⟨powerIntervalFromScaled (82236885451883549/500000000000000000:ℚ) (721356441581,724063982930), powerIntervalFromScaled (203604671491897781/1000000000000000000:ℚ) (984386617295,987643810712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (25131405544364,25237379147654), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320)⟩,⟨powerIntervalFromScaled (510423420935202219/1000000000000000000:ℚ) (3754616361037,3759860855928), powerIntervalFromScaled (280953808418416451/500000000000000000:ℚ) (4318736061248,4323906020115)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (57037467/40309760:ℚ) (21386639043919,21461004212947), powerIntervalFromScaled (146095192787/102789888000:ℚ) (21596397741106,21672458130911)⟩,⟨powerIntervalFromScaled (119049255456681761/1000000000000000000:ℚ) (450488878165,452483189341), powerIntervalFromScaled (165541652619549447/1000000000000000000:ℚ) (728188719620,730912087291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18155016170751,18204521709914), powerIntervalFromScaled (90346919103/68526592000:ℚ) (18319715620072,18370427794563)⟩,⟨powerIntervalFromScaled (164661381015250553/1000000000000000000:ℚ) (722555303425,725265628484), powerIntervalFromScaled (204113031860118239/1000000000000000000:ℚ) (987968765928,991232681746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25590407071677,25700440110973)⟩,⟨powerIntervalFromScaled (516419555074781761/1000000000000000000:ℚ) (3819035313967,3824277087852), powerIntervalFromScaled (568339850625749447/1000000000000000000:ℚ) (4390935088294,4396087621560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (146095192787/102789888000:ℚ) (21596397741106,21672458130911), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21807269353066,21885043410929)⟩,⟨powerIntervalFromScaled (12295184848801549/100000000000000000:ℚ) (472159760854,474218259915), powerIntervalFromScaled (84922207745444107/500000000000000000:ℚ) (755921173226,758707849295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90346919103/68526592000:ℚ) (18319715620072,18370427794563), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719)⟩,⟨powerIntervalFromScaled (82472203015055893/500000000000000000:ℚ) (724365063788,727079585661), powerIntervalFromScaled (20471636361538451/100000000000000000:ℚ) (992225417128,995497297043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25590407071677,25700440110973), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882)⟩,⟨powerIntervalFromScaled (52235278154511549/100000000000000000:ℚ) (3883115511132,3888353042156), powerIntervalFromScaled (287354720493094107/500000000000000000:ℚ) (4462799615768,4467933124632)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21807269353066,21885043410929), powerIntervalFromScaled (49131498887/34263296000:ℚ) (22019254818398,22098761057401)⟩,⟨powerIntervalFromScaled (126789682369817269/1000000000000000000:ℚ) (493779652369,495900771329), powerIntervalFromScaled (174082558052365943/1000000000000000000:ℚ) (783552614030,786400922444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18651540745567,18704704588254)⟩,⟨powerIntervalFromScaled (165323088862334057/1000000000000000000:ℚ) (726788711956,729508844129), powerIntervalFromScaled (205414892806982731/1000000000000000000:ℚ) (997160868855,1000441950259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882), powerIntervalFromScaled (31832944913/20557977600:ℚ) (26053926277658,26168097196199)⟩,⟨powerIntervalFromScaled (528222899428817269/1000000000000000000:ℚ) (3946842058039,3952073875279), powerIntervalFromScaled (581016171932165943/1000000000000000000:ℚ) (4534314182499,4539427123016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (49131498887/34263296000:ℚ) (22019254818398,22098761057401), powerIntervalFromScaled (74022074299/51394944000:ℚ) (22232355072343,22313612071176)⟩,⟨powerIntervalFromScaled (130562563601878687/1000000000000000000:ℚ) (515327004516,517509186873), powerIntervalFromScaled (178255872139895739/1000000000000000000:ℚ) (811063268853,813971557453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18651540745567,18704704588254), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18818667681921,18873076644832)⟩,⟨powerIntervalFromScaled (165797670494504261/1000000000000000000:ℚ) (729829712865,732556868073), powerIntervalFromScaled (206208843681221313/1000000000000000000:ℚ) (1002779833557,1006071348326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (26053926277658,26168097196199), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988)⟩,⟨powerIntervalFromScaled (534029709527878687/1000000000000000000:ℚ) (4010200312427,4015424995481), powerIntervalFromScaled (587259829321095739/1000000000000000000:ℚ) (4605463571316,4610554453993)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (74022074299/51394944000:ℚ) (22232355072343,22313612071176), powerIntervalFromScaled (29738760107/20557977600:ℚ) (22446571046809,22529597449579)⟩,⟨powerIntervalFromScaled (134270300330670353/1000000000000000000:ℚ) (536781196212,539022898463), powerIntervalFromScaled (91182075677565417/500000000000000000:ℚ) (838434051908,841400693049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18818667681921,18873076644832), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18986605037329,19042272035922)⟩,⟨powerIntervalFromScaled (83184195005284583/500000000000000000:ℚ) (733492008303,736227597380), powerIntervalFromScaled (207098438711529647/1000000000000000000:ℚ) (1009087437734,1012390611009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26521970203623,26640357944246)⟩,⟨powerIntervalFromScaled (539773014334470353/1000000000000000000:ℚ) (4073175878197,4078392056772), powerIntervalFromScaled (296720100410915417/500000000000000000:ℚ) (4676232803418,4681300192807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (29738760107/20557977600:ℚ) (22446571046809,22529597449579), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22661903670397,22746718186440)⟩,⟨powerIntervalFromScaled (137912702321958111/1000000000000000000:ℚ) (558122466689,560422159613), powerIntervalFromScaled (93203595518338249/500000000000000000:ℚ) (865646525174,868669916224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18986605037329,19042272035922), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818)⟩,⟨powerIntervalFromScaled (83517742312761751/500000000000000000:ℚ) (737780017299,740525448015), powerIntervalFromScaled (208083898626041889/1000000000000000000:ℚ) (1016089220950,1019405269897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26521970203623,26640357944246), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921)⟩,⟨powerIntervalFromScaled (545452618003358111/1000000000000000000:ℚ) (4135754599682,4140960953170), powerIntervalFromScaled (299778537942388249/500000000000000000:ℚ) (4746607133046,4751649647324)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22661903670397,22746718186440), powerIntervalFromScaled (149993104409/102789888000:ℚ) (22878353868427,22964975272123)⟩,⟨powerIntervalFromScaled (141489580933293717/1000000000000000000:ℚ) (579331856362,581688026106), powerIntervalFromScaled (47596197057769103/250000000000000000:ℚ) (892682862582,895761426321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19324913502887,19383135492653)⟩,⟨powerIntervalFromScaled (41949797428980897/250000000000000000:ℚ) (742698635729,745455311613), powerIntervalFromScaled (209165442436706283/1000000000000000000:ℚ) (1023791134322,1027121266886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26994545844477,27117229846941)⟩,⟨powerIntervalFromScaled (551068326323693717/1000000000000000000:ℚ) (4197922556177,4203117813227), powerIntervalFromScaled (151402561428219103/250000000000000000:ℚ) (4816572042412,4821588352956)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (149993104409/102789888000:ℚ) (22878353868427,22964975272123), powerIntervalFromScaled (75321378173/51394944000:ℚ) (23095922562965,23184369693549)⟩,⟨powerIntervalFromScaled (7250037454415491/50000000000000000:ℚ) (600391154287,602802303265), powerIntervalFromScaled (194296741663650117/1000000000000000000:ℚ) (919525817552,922658002474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19324913502887,19383135492653), powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413)⟩,⟨powerIntervalFromScaled (168659738849949883/1000000000000000000:ℚ) (748253235150,751022554293), powerIntervalFromScaled (10517164373284509/50000000000000000:ℚ) (1032199538488,1035544952131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26994545844477,27117229846941), powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232)⟩,⟨powerIntervalFromScaled (27830997334665491/50000000000000000:ℚ) (4259666056779,4264848994858), powerIntervalFromScaled (611599503231950117/1000000000000000000:ℚ) (4886113236863,4891102067820)⟩⟩])

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (75321378173/51394944000:ℚ) (23095922562965,23184369693549), powerIntervalFromScaled (17760892037/12092928000:ℚ) (23205126633686,23294493712645)⟩,⟨powerIntervalFromScaled (78812027694287151/500000000000000000:ℚ) (678016207439,680621165081), powerIntervalFromScaled (187101979553734767/1000000000000000000:ℚ) (870350297526,873383373093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413), powerIntervalFromScaled (186270808521/137053184000:ℚ) (19580776834975,19640949293053)⟩,⟨powerIntervalFromScaled (178252462405465233/1000000000000000000:ℚ) (811040670535,813948910418), powerIntervalFromScaled (101219807617612849/500000000000000000:ℚ) (976192482717,979434228617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232), powerIntervalFromScaled (108491873479/68526592000:ℚ) (27351955695079,27477914323702)⟩,⟨powerIntervalFromScaled (285642661114737151/500000000000000000:ℚ) (4424121737619,4429265692088), powerIntervalFromScaled (605444040659434767/1000000000000000000:ℚ) (4814646698018,4819663749122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (17760892037/12092928000:ℚ) (23205126633686,23294493712645), powerIntervalFromScaled (50430802761/34263296000:ℚ) (23314610672848,23404902434227)⟩,⟨powerIntervalFromScaled (3984160708060639/25000000000000000:ℚ) (688960753378,691591979901), powerIntervalFromScaled (23621474860279771/125000000000000000:ℚ) (883048723895,886107763323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186270808521/137053184000:ℚ) (19580776834975,19640949293053), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19666471117033,19727300278955)⟩,⟨powerIntervalFromScaled (22348552080620229/125000000000000000:ℚ) (814595176417,817511067983), powerIntervalFromScaled (5076713788716861/25000000000000000:ℚ) (980613283685,983863375788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108491873479/68526592000:ℚ) (27351955695079,27477914323702), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738)⟩,⟨powerIntervalFromScaled (14351233361543139/25000000000000000:ℚ) (4455335029820,4460470591934), powerIntervalFromScaled (76044198779167271/125000000000000000:ℚ) (4848386192297,4853390107537)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (50430802761/34263296000:ℚ) (23314610672848,23404902434227), powerIntervalFromScaled (303234468503/205579776000:ℚ) (23424374794803,23515595980705)⟩,⟨powerIntervalFromScaled (80546146342516257/500000000000000000:ℚ) (699855603168,702512732639), powerIntervalFromScaled (95412535510563441/500000000000000000:ℚ) (895691517488,898776147998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19666471117033,19727300278955), powerIntervalFromScaled (187014404563/137053184000:ℚ) (19752368779942,19813857928521)⟩,⟨powerIntervalFromScaled (89674367098636559/500000000000000000:ℚ) (818316468078,821240346631), powerIntervalFromScaled (101860831448233743/500000000000000000:ℚ) (985210632927,988469374369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738), powerIntervalFromScaled (326774924311/205579776000:ℚ) (27591648701946,27719815496621)⟩,⟨powerIntervalFromScaled (288398620170066257/500000000000000000:ℚ) (4486434539354,4491561429897), powerIntervalFromScaled (305623511306363441/500000000000000000:ℚ) (4882011941379,4887002432301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (303234468503/205579776000:ℚ) (23424374794803,23515595980705), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23534419113708,23626574474278)⟩,⟨powerIntervalFromScaled (40700406398433271/250000000000000000:ℚ) (710698759882,713381428863), powerIntervalFromScaled (1541294171929669/8000000000000000:ℚ) (908276702223,911386554137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187014404563/137053184000:ℚ) (19752368779942,19813857928521), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021)⟩,⟨powerIntervalFromScaled (1439467548275931/8000000000000000:ℚ) (822205419532,825137619099), powerIntervalFromScaled (51099743973091729/250000000000000000:ℚ) (989985454954,993253147207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326774924311/205579776000:ℚ) (27591648701946,27719815496621), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447)⟩,⟨powerIntervalFromScaled (144882254077008271/250000000000000000:ℚ) (4517418630309,4522536576072), powerIntervalFromScaled (4912994500864869/8000000000000000:ℚ) (4915522246274,4920499030779)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23534419113708,23626574474278), powerIntervalFromScaled (101511257459/68526592000:ℚ) (23644743743519,23737838036936)⟩,⟨powerIntervalFromScaled (164494404258795883/1000000000000000000:ℚ) (721488261829,724196109398), powerIntervalFromScaled (194481875911475177/1000000000000000000:ℚ) (920802333355,923937040101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021), powerIntervalFromScaled (37551600121/27410636800:ℚ) (19924774555845,19987593547596)⟩,⟨powerIntervalFromScaled (180542573022524823/1000000000000000000:ℚ) (826262932976,829203786225), powerIntervalFromScaled (205100517050504117/1000000000000000000:ℚ) (994938699789,998215642582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447), powerIntervalFromScaled (65614845637/41115955200:ℚ) (27832478531315,27962873629133)⟩,⟨powerIntervalFromScaled (582244638904295883/1000000000000000000:ℚ) (4548285679959,4553394413715), powerIntervalFromScaled (616985435131175177/1000000000000000000:ℚ) (4948915421026,4953878223338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (101511257459/68526592000:ℚ) (23644743743519,23737838036936), powerIntervalFromScaled (152591712157/102789888000:ℚ) (23755348797998,23849386790462)⟩,⟨powerIntervalFromScaled (83085302991015417/500000000000000000:ℚ) (732222181644,734954849412), powerIntervalFromScaled (24535669999828221/125000000000000000:ℚ) (933266496756,936425694876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37551600121/27410636800:ℚ) (19924774555845,19987593547596), powerIntervalFromScaled (94064899313/68526592000:ℚ) (20011282822298,20074771681256)⟩,⟨powerIntervalFromScaled (22647018865246779/125000000000000000:ℚ) (830489938658,833439776818), powerIntervalFromScaled (102913156392684583/500000000000000000:ℚ) (1000071342834,1003357834070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65614845637/41115955200:ℚ) (27832478531315,27962873629133), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410)⟩,⟨powerIntervalFromScaled (292472042380815417/500000000000000000:ℚ) (4579034078624,4584133339098), powerIntervalFromScaled (77478795649178221/125000000000000000:ℚ) (4982189792577,4987138343218)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (152591712157/102789888000:ℚ) (23755348797998,23849386790462), powerIntervalFromScaled (305833076251/205579776000:ℚ) (23866234390708,23961220856428)⟩,⟨powerIntervalFromScaled (83915104078293509/500000000000000000:ℚ) (742898625427,745655757550), powerIntervalFromScaled (198072199565426619/1000000000000000000:ℚ) (945667308222,948850637369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (20011282822298,20074771681256), powerIntervalFromScaled (188501596647/137053184000:ℚ) (20097994776521,20162156806879)⟩,⟨powerIntervalFromScaled (181834205389473381/1000000000000000000:ℚ) (834887394739,837846547515), powerIntervalFromScaled (103288194706706491/500000000000000000:ℚ) (1005384384736,1008680720409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410), powerIntervalFromScaled (109791177353/68526592000:ℚ) (28074446040641,28207089639829)⟩,⟨powerIntervalFromScaled (293813665303393509/500000000000000000:ℚ) (4609662229559,4614751761399), powerIntervalFromScaled (622659077905526619/1000000000000000000:ℚ) (5015343700657,5020277736417)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (305833076251/205579776000:ℚ) (23866234390708,23961220856428), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23977400635018,24073340356203)⟩,⟨powerIntervalFromScaled (84736594132775261/500000000000000000:ℚ) (753515731911,756296975103), powerIntervalFromScaled (39968474104234527/200000000000000000:ℚ) (958002912814,961210015756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188501596647/137053184000:ℚ) (20097994776521,20162156806879), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217)⟩,⟨powerIntervalFromScaled (36503352895485473/200000000000000000:ℚ) (839456287131,842425082626), powerIntervalFromScaled (103675386576574739/500000000000000000:ℚ) (1010878851238,1014185325351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (28074446040641,28207089639829), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760)⟩,⟨powerIntervalFromScaled (295147176629425261/500000000000000000:ℚ) (4640168548823,4645248102568), powerIntervalFromScaled (125094309695374527/200000000000000000:ℚ) (5048375497665,5053294761573)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23977400635018,24073340356203), powerIntervalFromScaled (2457059041/1644638208:ℚ) (24088847644100,24185745410948)⟩,⟨powerIntervalFromScaled (85549761940940297/500000000000000000:ℚ) (764071671679,766876675220), powerIntervalFromScaled (40319169774011943/200000000000000000:ℚ) (970271484221,973502006838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217), powerIntervalFromScaled (189245192689/137053184000:ℚ) (20272030053839,20337548360890)⟩,⟨powerIntervalFromScaled (36644771227148057/200000000000000000:ℚ) (844197629347,847176393978), powerIntervalFromScaled (104074745063259703/500000000000000000:ℚ) (1016555793038,1019872697518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760), powerIntervalFromScaled (330672835933/205579776000:ℚ) (28317552084630,28452464444392)⟩,⟨powerIntervalFromScaled (296472564814540297/500000000000000000:ℚ) (4670551465161,4675620797217), powerIntervalFromScaled (125653550442891943/200000000000000000:ℚ) (5081283548555,5086187789848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (2457059041/1644638208:ℚ) (24088847644100,24185745410948), powerIntervalFromScaled (153891016031/102789888000:ℚ) (24200575530935,24298436141617)⟩,⟨powerIntervalFromScaled (2698581135419831/15625000000000000:ℚ) (774564646413,777393062156), powerIntervalFromScaled (203332610710495369/1000000000000000000:ℚ) (982471224154,985724815437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189245192689/137053184000:ℚ) (20272030053839,20337548360890), powerIntervalFromScaled (1115394063/806195200:ℚ) (20359353529414,20425554952393)⟩,⟨powerIntervalFromScaled (183955508211904631/1000000000000000000:ℚ) (849112462326,852101520740), powerIntervalFromScaled (6530392698725963/31250000000000000:ℚ) (1022416285622,1025743910239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (28317552084630,28452464444392), powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736)⟩,⟨powerIntervalFromScaled (2326482955936989/3906250000000000:ℚ) (4700809419894,4705868292496), powerIntervalFromScaled (631047664522395369/1000000000000000000:ℚ) (5114066230723,5118955204820)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (153891016031/102789888000:ℚ) (24200575530935,24298436141617), powerIntervalFromScaled (102810561333/68526592000:ℚ) (24312584408307,24411412668963)⟩,⟨powerIntervalFromScaled (10893885773171309/62500000000000000:ℚ) (784992888178,787844370555), powerIntervalFromScaled (205052632234683797/1000000000000000000:ℚ) (994600361766,997876673811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20359353529414,20425554952393), powerIntervalFromScaled (189988788731/137053184000:ℚ) (20446880997718,20513768862090)⟩,⟨powerIntervalFromScaled (184711748452616203/1000000000000000000:ℚ) (854201854264,857201529256), powerIntervalFromScaled (13113751736334941/62500000000000000:ℚ) (1028461429108,1031800061389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736), powerIntervalFromScaled (331972139807/205579776000:ℚ) (28561797515265,28698998955622)⟩,⟨powerIntervalFromScaled (37387365726540059/62500000000000000:ℚ) (4730940866803,4735989047995), powerIntervalFromScaled (633811260900583797/1000000000000000000:ℚ) (5146721933894,5151595402363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (102810561333/68526592000:ℚ) (24312584408307,24411412668963), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (87939220415237231/500000000000000000:ℚ) (795354658734,798228864759), powerIntervalFromScaled (206755889728000351/1000000000000000000:ℚ) (1006657153098,1009955841100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189988788731/137053184000:ℚ) (20446880997718,20513768862090), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (185492604503599649/1000000000000000000:ℚ) (859466900424,862477512852), powerIntervalFromScaled (105345950114212769/500000000000000000:ℚ) (1034692348078,1038042273221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (28561797515265,28698998955622), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (300399875763137231/500000000000000000:ℚ) (4760944272017,4765981535614), powerIntervalFromScaled (636558516944800351/1000000000000000000:ℚ) (5179249060025,5184106790556)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T25Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T25Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (873761877487896209/1000000000000000000:ℚ) (8215461170564,8217762561878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (882262208819296209/1000000000000000000:ℚ) (8332137600152,8334304202609)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2226007727158,2241261110308)⟩,⟨powerIntervalFromScaled (164107253125316113/250000000000000000:ℚ) (5416414128781,5421148428400), powerIntervalFromScaled (190514439215987687/250000000000000000:ℚ) (6731333050356,6735130561270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1264494544942,1276436327515)⟩,⟨powerIntervalFromScaled (188227872695141113/250000000000000000:ℚ) (6613975969434,6617873125134), powerIntervalFromScaled (211787890784262687/250000000000000000:ℚ) (7853561503701,7856265818707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417)⟩,⟨powerIntervalFromScaled (175563136397591113/250000000000000000:ℚ) (5975839831360,5980225486011), powerIntervalFromScaled (202053543102262687/250000000000000000:ℚ) (7333327857051,7336569487034)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2226007727158,2241261110308), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2668614275282,2684686609571)⟩,⟨powerIntervalFromScaled (134949764287418619/200000000000000000:ℚ) (5637997053292,5642602651400), powerIntervalFromScaled (96844373619865071/125000000000000000:ℚ) (6895321337174,6898974741848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1264494544942,1276436327515), powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547)⟩,⟨powerIntervalFromScaled (156489270787898619/200000000000000000:ℚ) (6995257252253,6998820105879), powerIntervalFromScaled (108863288397565071/125000000000000000:ℚ) (8176381227797,8178727240070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417), powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195)⟩,⟨powerIntervalFromScaled (143727967134938619/200000000000000000:ℚ) (6180040586458,6184280010684), powerIntervalFromScaled (102556439768265071/125000000000000000:ℚ) (7495622087949,7498701564376)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2668614275282,2684686609571), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2906413612126,2922783879385)⟩,⟨powerIntervalFromScaled (703792727606078621/1000000000000000000:ℚ) (5994940191974,5999312584697), powerIntervalFromScaled (753200965457062577/1000000000000000000:ℚ) (6617680335956,6621574391415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1594349167584,1607711284547), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1775006293819,1789009410575)⟩,⟨powerIntervalFromScaled (817170174487078621/1000000000000000000:ℚ) (7451995021103,7455118582922), powerIntervalFromScaled (860627476226862577/1000000000000000000:ℚ) (8036194909923,8038698788668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509)⟩,⟨powerIntervalFromScaled (746168333093678621/1000000000000000000:ℚ) (6527869024744,6531837408832), powerIntervalFromScaled (797011107758162577/1000000000000000000:ℚ) (7185730708571,7189115371092)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2906413612126,2922783879385), powerIntervalFromScaled (59732172613/102789888000:ℚ) (3029475334571,3045964530064)⟩,⟨powerIntervalFromScaled (71431049046151873/100000000000000000:ℚ) (6125884107520,6130163263178), powerIntervalFromScaled (184972790085652863/250000000000000000:ℚ) (6448031134785,6452064117088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1775006293819,1789009410575), powerIntervalFromScaled (15987314903/34263296000:ℚ) (1869313148330,1883616980159)⟩,⟨powerIntervalFromScaled (83054524545201873/100000000000000000:ℚ) (7630322320057,7633263409474), powerIntervalFromScaled (213257973043327863/250000000000000000:ℚ) (7933093261167,7935711026661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768)⟩,⟨powerIntervalFromScaled (75578863809111873/100000000000000000:ℚ) (6650823283025,6654689469476), powerIntervalFromScaled (195551774062952863/250000000000000000:ℚ) (6992141727067,6995707434489)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (59732172613/102789888000:ℚ) (3029475334571,3045964530064), powerIntervalFromScaled (894817157/1511616000:ℚ) (3155325805600,3171913103777)⟩,⟨powerIntervalFromScaled (356126235748256591/500000000000000000:ℚ) (6100192470928,6104490236989), powerIntervalFromScaled (73747351125953903/100000000000000000:ℚ) (6417363886211,6421421308716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15987314903/34263296000:ℚ) (1869313148330,1883616980159), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735)⟩,⟨powerIntervalFromScaled (415677919800356591/500000000000000000:ℚ) (7641172235768,7644102030200), powerIntervalFromScaled (85348972988363903/100000000000000000:ℚ) (7939296073332,7941907040833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607)⟩,⟨powerIntervalFromScaled (376369550106756591/500000000000000000:ℚ) (6611770220646,6615669220967), powerIntervalFromScaled (77890198182603903/100000000000000000:ℚ) (6949148301163,6952753188021)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3155325805600,3171913103777), powerIntervalFromScaled (61962960739/102789888000:ℚ) (3283975363754,3300639347899)⟩,⟨powerIntervalFromScaled (177334028504069511/250000000000000000:ℚ) (6063843642657,6068167475590), powerIntervalFromScaled (734201031420379907/1000000000000000000:ℚ) (6375926417059,6380016531437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1966288986682,1980879422735), powerIntervalFromScaled (3346182189/6852659200:ℚ) (2065946109730,2080808361003)⟩,⟨powerIntervalFromScaled (207829803176469511/250000000000000000:ℚ) (7640681875427,7643612180807), powerIntervalFromScaled (853104713312179907/1000000000000000000:ℚ) (7934079744587,7936696429403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524)⟩,⟨powerIntervalFromScaled (187184128488444511/250000000000000000:ℚ) (6560621770635,6564563250794), powerIntervalFromScaled (774647517588679907/1000000000000000000:ℚ) (6893928129917,6897582782459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (61962960739/102789888000:ℚ) (3283975363754,3300639347899), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3415434197044,3432152866116)⟩,⟨powerIntervalFromScaled (352782908236604619/500000000000000000:ℚ) (6016952560113,6021309561558), powerIntervalFromScaled (182519641839390939/250000000000000000:ℚ) (6323846043843,6327976702646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/6852659200:ℚ) (2065946109730,2080808361003), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2168296596637,2183415205604)⟩,⟨powerIntervalFromScaled (415219791262204619/500000000000000000:ℚ) (7628908363129,7631850922887), powerIntervalFromScaled (212970373189990939/250000000000000000:ℚ) (7917514291244,7920149100110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2890282407106,2906635348524), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788)⟩,⟨powerIntervalFromScaled (371892322103004619/500000000000000000:ℚ) (6497515180275,6501508288911), powerIntervalFromScaled (192361965755590939/250000000000000000:ℚ) (6826627859983,6830342313176)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3415434197044,3432152866116), powerIntervalFromScaled (12838749773/20557977600:ℚ) (3549712347791,3566463123079)⟩,⟨powerIntervalFromScaled (43809138313368051/62500000000000000:ℚ) (5959654507124,5964051331679), powerIntervalFromScaled (18127780848025857/25000000000000000:ℚ) (6261270362934,6265448928587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2168296596637,2183415205604), powerIntervalFromScaled (17474506987/34263296000:ℚ) (2273352313669,2288711163568)⟩,⟨powerIntervalFromScaled (51795088060311801/62500000000000000:ℚ) (7605927693350,7608894097832), powerIntervalFromScaled (21245624849043357/25000000000000000:ℚ) (7889688651002,7892353792464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3180446075724,3197050192254)⟩,⟨powerIntervalFromScaled (46117969131024301/62500000000000000:ℚ) (6422612050067,6426665304829), powerIntervalFromScaled (19082686547233357/25000000000000000:ℚ) (6747418373875,6751201999028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (12838749773/20557977600:ℚ) (3549712347791,3566463123079), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821)⟩,⟨powerIntervalFromScaled (4346763716693687/6250000000000000:ℚ) (5892105278191,5896548042519), powerIntervalFromScaled (719304439755815623/1000000000000000000:ℚ) (6188367446888,6192600702100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/34263296000:ℚ) (2273352313669,2288711163568), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264)⟩,⟨powerIntervalFromScaled (1290889710822953/1562500000000000:ℚ) (7571834770055,7574836367159), powerIntervalFromScaled (846940443168015623/1000000000000000000:ℚ) (7850710769656,7853418165728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3180446075724,3197050192254), powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459)⟩,⟨powerIntervalFromScaled (4569058659419937/6250000000000000:ℚ) (6336098634994,6340219809939), powerIntervalFromScaled (756231066962515623/1000000000000000000:ℚ) (6656495111794,6660356505362)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821), powerIntervalFromScaled (66424536991/102789888000:ℚ) (3826766069906,3843511042960)⟩,⟨powerIntervalFromScaled (344589467020873787/500000000000000000:ℚ) (5814481414979,5818975608275), powerIntervalFromScaled (712663917197937787/1000000000000000000:ℚ) (6105326117178,6109620176846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2381124922452,2396707246264), powerIntervalFromScaled (18218103029/34263296000:ℚ) (2491625887751,2507414276869)⟩,⟨powerIntervalFromScaled (411394305325423787/500000000000000000:ℚ) (7526743510297,7529791317344), powerIntervalFromScaled (843233396676037787/1000000000000000000:ℚ) (7800707759524,7803468958646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3485813320366,3502551752064)⟩,⟨powerIntervalFromScaled (361637431565673787/500000000000000000:ℚ) (6238186235205,6242382249304), powerIntervalFromScaled (748223769226537787/1000000000000000000:ℚ) (6554078485540,6558025359162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/102789888000:ℚ) (3826766069906,3843511042960), powerIntervalFromScaled (33769965527/51394944000:ℚ) (3969561037823,3986266978708)⟩,⟨powerIntervalFromScaled (682041914250414749/1000000000000000000:ℚ) (5726980521837,5731530917735), powerIntervalFromScaled (176298939415310907/250000000000000000:ℚ) (6012356302511,6016716527193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/34263296000:ℚ) (2491625887751,2507414276869), powerIntervalFromScaled (371798021/685265920:ℚ) (2604866484793,2620842897411)⟩,⟨powerIntervalFromScaled (818584322380114749/1000000000000000000:ℚ) (7470787018800,7473891635652), powerIntervalFromScaled (209677443969185907/250000000000000000:ℚ) (7739826139176,7742652230495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3485813320366,3502551752064), powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681)⟩,⟨powerIntervalFromScaled (714568842853114749/1000000000000000000:ℚ) (6129111684882,6133388491701), powerIntervalFromScaled (184822758153810907/250000000000000000:ℚ) (6440414395248,6444453467118)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (13/64:ℚ) (299971111493,304790761180)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (3969561037823,3986266978708), powerIntervalFromScaled (68655325117/102789888000:ℚ) (4115214124449,4131856206683)⟩,⟨powerIntervalFromScaled (84259620405229791/125000000000000000:ℚ) (5629821669704,5634432239695), powerIntervalFromScaled (696906453945745883/1000000000000000000:ℚ) (5909689495360,5914120406437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2604866484793,2620842897411), powerIntervalFromScaled (1115394063/2015488000:ℚ) (2720857806171,2737003575407)⟩,⟨powerIntervalFromScaled (101695278296179791/125000000000000000:ℚ) (7404117842786,7407289366252), powerIntervalFromScaled (833375909248745883/1000000000000000000:ℚ) (7668232168052,7671133697057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3644238220153,3660997692681), powerIntervalFromScaled (649651937/1007744000:ℚ) (3806511414975,3823259984153)⟩,⟨powerIntervalFromScaled (88117073186854791/125000000000000000:ℚ) (6009137950817,6013500429468), powerIntervalFromScaled (729438735712745883/1000000000000000000:ℚ) (6315774863465,6319911751133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (299971111493,304790761180), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/102789888000:ℚ) (4115214124449,4131856206683), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4263734708501,4280287558554)⟩,⟨powerIntervalFromScaled (33264514739854629/50000000000000000:ℚ) (5523245900996,5527919729510), powerIntervalFromScaled (687802951407473797/1000000000000000000:ℚ) (5797579324168,5802084520827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2015488000:ℚ) (2720857806171,2737003575407), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129)⟩,⟨powerIntervalFromScaled (40386419481979629/50000000000000000:ℚ) (7326908320041,7330156259615), powerIntervalFromScaled (827238583235273797/1000000000000000000:ℚ) (7586112295063,7589099180643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1007744000:ℚ) (3806511414975,3823259984153), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308)⟩,⟨powerIntervalFromScaled (34719187466084629/50000000000000000:ℚ) (5878554855967,5883006703459), powerIntervalFromScaled (718673222354873797/1000000000000000000:ℚ) (6180458806125,6184697920891)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4263734708501,4280287558554), powerIntervalFromScaled (36000753653/51394944000:ℚ) (4569415281598,4585711386601)⟩,⟨powerIntervalFromScaled (80034299319136419/125000000000000000:ℚ) (5223346587861,5228182517986), powerIntervalFromScaled (682323519604939909/1000000000000000000:ℚ) (5730425155586,5734973374772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2839610768373,2855906610129), powerIntervalFromScaled (10038546567/17131648000:ℚ) (3085444437353,3101980140861)⟩,⟨powerIntervalFromScaled (98580939890886419/125000000000000000:ℚ) (7076158083818,7079646143865), powerIntervalFromScaled (824735913617739909/1000000000000000000:ℚ) (7552705229249,7555726477299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308), powerIntervalFromScaled (5846867433/8565824000:ℚ) (4316572312018,4333087706117)⟩,⟨powerIntervalFromScaled (83192095325186419/125000000000000000:ℚ) (5526226658765,5530898757585), powerIntervalFromScaled (711432172742639909/1000000000000000000:ℚ) (6089961568122,6094266702346)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/51394944000:ℚ) (4569415281598,4585711386601), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4886675425674,4902606865449)⟩,⟨powerIntervalFromScaled (309040222183568773/500000000000000000:ℚ) (4961714400831,4966671758836), powerIntervalFromScaled (82390438007482871/125000000000000000:ℚ) (5448829724139,5453545989649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/17131648000:ℚ) (3085444437353,3101980140861), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329)⟩,⟨powerIntervalFromScaled (386213428639568773/500000000000000000:ℚ) (6865160317795,6868840647393), powerIntervalFromScaled (100940073560545371/125000000000000000:ℚ) (7324162801223,7327413436850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/8565824000:ℚ) (4316572312018,4333087706117), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105)⟩,⟨powerIntervalFromScaled (319554942000768773/500000000000000000:ℚ) (5209514355658,5214357181281), powerIntervalFromScaled (85550975127232871/125000000000000000:ℚ) (5755940535426,5760472539404)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4886675425674,4902606865449), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (319511228716412769/500000000000000000:ℚ) (5208476353772,5213319694741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3342451527868,3359142736329), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (396722423606712769/500000000000000000:ℚ) (7138944059189,7142373164748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (330038590382312769/500000000000000000:ℚ) (5460317278608,5465027087133)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027)⟩,⟨powerIntervalFromScaled (1653933910973/10000000000000:ℚ) (727238939978,729960113073), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008)⟩,⟨powerIntervalFromScaled (492603150499/1250000000000:ℚ) (2575869046511,2580852350191), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821)⟩,⟨powerIntervalFromScaled (1028154223179/10000000000000:ℚ) (363867540857,365589604536), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9621277492305,9622966089027), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (103174281809358887/250000000000000000:ℚ) (2754994209872,2760059640629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7325705064384,7336074796008), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (87026612879184377/1000000000000000000:ℚ) (285413787561,286863804577), powerIntervalFromScaled (160563592507383887/250000000000000000:ℚ) (5246891410965,5251715483876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87516188344433887/250000000000000000:ℚ) (2167688948636,2172416568092)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16103375860940,16138447577926)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (240726966611896209/1000000000000000000:ℚ) (1256365350330,1260084375944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856)⟩,⟨powerIntervalFromScaled (68375303795103791/1000000000000000000:ℚ) (200858309275,201979841729), powerIntervalFromScaled (218465612776320487/500000000000000000:ℚ) (2993768011565,2998917263526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452231979237796209/1000000000000000000:ℚ) (3147690234893,3152878983956)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16103375860940,16138447577926), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17360466023514,17404248146476)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105875996570897427/500000000000000000:ℚ) (1042284275523,1045647887849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13031658546968,13047424873856), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14154505568148,14176979798497)⟩,⟨powerIntervalFromScaled (55487420828052573/500000000000000000:ℚ) (406681111276,408541035989), powerIntervalFromScaled (320907200474817303/1000000000000000000:ℚ) (1909773909239,1914284531284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173)⟩,⟨powerIntervalFromScaled (196290611776482697/1000000000000000000:ℚ) (933302869272,936462138512), powerIntervalFromScaled (227351492055747427/500000000000000000:ℚ) (3172773946241,3177968101112)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17360466023514,17404248146476), powerIntervalFromScaled (67231787417/51394944000:ℚ) (18008304692112,18056741166605)⟩,⟨powerIntervalFromScaled (306103348403519/5000000000000000:ℚ) (170989820634,171984025714), powerIntervalFromScaled (183457496139669573/1000000000000000000:ℚ) (845766121217,848748175375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14154505568148,14176979798497), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14734881908434,14760985913593)⟩,⟨powerIntervalFromScaled (146118029161530427/1000000000000000000:ℚ) (607141638769,609570185992), powerIntervalFromScaled (1296876879279481/5000000000000000:ℚ) (1400607015777,1404535490519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912)⟩,⟨powerIntervalFromScaled (1511928802269519/5000000000000000:ℚ) (1751357197750,1755710281970), powerIntervalFromScaled (442862313370369573/1000000000000000000:ℚ) (3053146150001,3058311944110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (18008304692112,18056741166605), powerIntervalFromScaled (100510561/75580800:ℚ) (18669060600308,18722354646316)⟩,⟨powerIntervalFromScaled (18139069593090771/250000000000000000:ℚ) (218995540693,220191219945), powerIntervalFromScaled (199213422655865429/1000000000000000000:ℚ) (953614291351,956812962461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14734881908434,14760985913593), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883)⟩,⟨powerIntervalFromScaled (137234613287434571/1000000000000000000:ℚ) (554129733436,556418666930), powerIntervalFromScaled (63696499998859229/250000000000000000:ℚ) (1364654930478,1368533273441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268)⟩,⟨powerIntervalFromScaled (82502248597840771/250000000000000000:ℚ) (1989182057515,1993764491587), powerIntervalFromScaled (475562262951065429/1000000000000000000:ℚ) (3386986743359,3392215771866)⟩⟩])))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18669060600308,18722354646316), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19342774195823,19401131835532)⟩,⟨powerIntervalFromScaled (10308292610674653/125000000000000000:ℚ) (263891811491,265262120003), powerIntervalFromScaled (26695535362071549/125000000000000000:ℚ) (1055303327476,1058690227898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15327952600101,15357874286883), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15933761178853,15967691427943)⟩,⟨powerIntervalFromScaled (16222469732790951/125000000000000000:ℚ) (510832630042,513002183806), powerIntervalFromScaled (31455557391912847/125000000000000000:ℚ) (1340214462723,1344057956188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673)⟩,⟨powerIntervalFromScaled (44586025520312153/125000000000000000:ℚ) (2227688101884,2232459723475), powerIntervalFromScaled (63418690601334049/125000000000000000:ℚ) (3721725705039,3726970983583)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19342774195823,19401131835532), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19684502620555,19745470182943)⟩,⟨powerIntervalFromScaled (15091164974894023/125000000000000000:ℚ) (459779041990,461801048460), powerIntervalFromScaled (191726552550304101/1000000000000000000:ℚ) (901861645769,904958672885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15933761178853,15967691427943), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16241455609271,16277462639638)⟩,⟨powerIntervalFromScaled (155074201780195899/1000000000000000000:ℚ) (662098970422,664665272328), powerIntervalFromScaled (27521497737230977/125000000000000000:ℚ) (1103197831812,1106668452633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22687331457396,22772357748383)⟩,⟨powerIntervalFromScaled (51525486122656523/125000000000000000:ℚ) (2750199370972,2755262824579), powerIntervalFromScaled (494415309094304101/1000000000000000000:ℚ) (3584328870513,3589572901011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19684502620555,19745470182943), powerIntervalFromScaled (35288984803/25697472000:ℚ) (20029485395148,20093115423110)⟩,⟨powerIntervalFromScaled (125106582103641411/1000000000000000000:ℚ) (484260804201,486354523023), powerIntervalFromScaled (197318967808231581/1000000000000000000:ℚ) (940433563290,943606736464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16241455609271,16277462639638), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535)⟩,⟨powerIntervalFromScaled (152944255849268419/1000000000000000000:ℚ) (648894193540,651428012767), powerIntervalFromScaled (219198119024758589/1000000000000000000:ℚ) (1096097206857,1099555606242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22687331457396,22772357748383), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473)⟩,⟨powerIntervalFromScaled (425389465787741411/1000000000000000000:ℚ) (2879273732121,2884386318198), powerIntervalFromScaled (509035135444531581/1000000000000000000:ℚ) (3739750487823,3744995387969)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (20029485395148,20093115423110), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20377727428676,20444072807119)⟩,⟨powerIntervalFromScaled (129119539672074201/1000000000000000000:ℚ) (507051683409,509210569477), powerIntervalFromScaled (101274018922120529/500000000000000000:ℚ) (976954139781,980197325678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16552350555108,16590483186535), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16866451285699,16906758700155)⟩,⟨powerIntervalFromScaled (75591686426079471/500000000000000000:ℚ) (638040631282,640547464554), powerIntervalFromScaled (218593944331925799/1000000000000000000:ℚ) (1091699281787,1095150078663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503)⟩,⟨powerIntervalFromScaled (438332375818574201/1000000000000000000:ℚ) (3007762402721,3012915703342), powerIntervalFromScaled (261707887891320529/500000000000000000:ℚ) (3894631348817,3899867956918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20377727428676,20444072807119), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20729233598891,20798347552962)⟩,⟨powerIntervalFromScaled (132766182490095951/1000000000000000000:ℚ) (528044819895,530262435723), powerIntervalFromScaled (51852895418322793/250000000000000000:ℚ) (1011310701841,1014617970998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16866451285699,16906758700155), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310)⟩,⟨powerIntervalFromScaled (37448424072977207/250000000000000000:ℚ) (629515703670,632001156121), powerIntervalFromScaled (218361431807604049/1000000000000000000:ℚ) (1090008247875,1093456114806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503), powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887)⟩,⟨powerIntervalFromScaled (451030854213995951/1000000000000000000:ℚ) (3135519916477,3140705940201), powerIntervalFromScaled (134388827441447793/250000000000000000:ℚ) (4048822210483,4054041843562)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20729233598891,20798347552962), powerIntervalFromScaled (287888848739/205579776000:ℚ) (20906212251100,20976730558262)⟩,⟨powerIntervalFromScaled (152067657873319909/1000000000000000000:ℚ) (643483929197,646004329202), powerIntervalFromScaled (48496506886075219/250000000000000000:ℚ) (917384666397,920512615679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17183763033715,17226294773310), powerIntervalFromScaled (88116130977/68526592000:ℚ) (17343624664579,17387287257031)⟩,⟨powerIntervalFromScaled (41239575644699781/250000000000000000:ℚ) (724453959698,727168687553), powerIntervalFromScaled (202479398644280091/1000000000000000000:ℚ) (976471935220,979714209555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887), powerIntervalFromScaled (51322503023/34263296000:ℚ) (24226927124276,24325015173238)⟩,⟨powerIntervalFromScaled (479506291454219909/1000000000000000000:ℚ) (3427980058592,3433213521018), powerIntervalFromScaled (132203622260475219/250000000000000000:ℚ) (3953282425441,3958513583268)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (287888848739/205579776000:ℚ) (20906212251100,20976730558262), powerIntervalFromScaled (144502121401/102789888000:ℚ) (21084008752670,21155944846010)⟩,⟨powerIntervalFromScaled (1201112504453317/7812500000000000:ℚ) (653832585691,656378597480), powerIntervalFromScaled (39202447348812781/200000000000000000:ℚ) (931375525236,934531023076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88116130977/68526592000:ℚ) (17343624664579,17387287257031), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17504290995721,17549096960704)⟩,⟨powerIntervalFromScaled (32934510357307219/200000000000000000:ℚ) (722626706316,725337197080), powerIntervalFromScaled (6328636190064857/31250000000000000:ℚ) (976731573633,979974338832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (24226927124276,24325015173238), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716)⟩,⟨powerIntervalFromScaled (3795420999122067/7812500000000000:ℚ) (3493860077282,3499099205428), powerIntervalFromScaled (107111326682932781/200000000000000000:ℚ) (4026913060706,4032135623244)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (21084008752670,21155944846010), powerIntervalFromScaled (58023927373/41115955200:ℚ) (21262623704707,21335991059354)⟩,⟨powerIntervalFromScaled (155324645164891811/1000000000000000000:ℚ) (663657085562,666227195345), powerIntervalFromScaled (197945677457243821/1000000000000000000:ℚ) (944787547657,947969172545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17504290995721,17549096960704), powerIntervalFromScaled (88859727019/68526592000:ℚ) (17665762671161,17711724572806)⟩,⟨powerIntervalFromScaled (164480971197556179/1000000000000000000:ℚ) (721402441217,724110089427), powerIntervalFromScaled (202647130530008189/1000000000000000000:ℚ) (977650417996,980894919541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24676914607305,24778906715508)⟩,⟨powerIntervalFromScaled (492059608091691811/1000000000000000000:ℚ) (3559479832615,3564722844236), powerIntervalFromScaled (542237243072643821/1000000000000000000:ℚ) (4100290380692,4105502469137)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (58023927373/41115955200:ℚ) (21262623704707,21335991059354), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21442057706441,21516869839459)⟩,⟨powerIntervalFromScaled (156814151833090937/1000000000000000000:ℚ) (672947616945,675540323809), powerIntervalFromScaled (12486630756936279/62500000000000000:ℚ) (957609960618,960816309755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88859727019/68526592000:ℚ) (17665762671161,17711724572806), powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505)⟩,⟨powerIntervalFromScaled (10273988367776221/62500000000000000:ℚ) (720781821697,723488027792), powerIntervalFromScaled (202871951521509063/1000000000000000000:ℚ) (979230707029,982478191976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24676914607305,24778906715508), powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572)⟩,⟨powerIntervalFromScaled (498243242092890937/1000000000000000000:ℚ) (3624823065656,3630068231317), powerIntervalFromScaled (34303505770142529/62500000000000000:ℚ) (4173397608880,4178597401159)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21442057706441,21516869839459), powerIntervalFromScaled (17197083823/12092928000:ℚ) (21622311355238,21698581825522)⟩,⟨powerIntervalFromScaled (19776335342878871/125000000000000000:ℚ) (681694913367,684308728520), powerIntervalFromScaled (201533225266661673/1000000000000000000:ℚ) (969832483230,973062171668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17828040332731,17875170779505), powerIntervalFromScaled (89603323061/68526592000:ℚ) (17991124620093,18039436264675)⟩,⟨powerIntervalFromScaled (164381330818038327/1000000000000000000:ℚ) (720765962611,723472131844), powerIntervalFromScaled (25398881828496129/125000000000000000:ℚ) (981475087633,984726803452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572), powerIntervalFromScaled (156566116817/102789888000:ℚ) (25131405544364,25237379147654)⟩,⟨powerIntervalFromScaled (63045572724091371/125000000000000000:ℚ) (3689873805445,3695119448167), powerIntervalFromScaled (555412957479861673/1000000000000000000:ℚ) (4246218245707,4251403976122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (17197083823/12092928000:ℚ) (21622311355238,21698581825522), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21803385246614,21881127654784)⟩,⟨powerIntervalFromScaled (159514002022602219/1000000000000000000:ℚ) (689890243909,692523689881), powerIntervalFromScaled (101593411791616451/500000000000000000:ℚ) (981445318457,984696978206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89603323061/68526592000:ℚ) (17991124620093,18039436264675), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18155016170751,18204521709914)⟩,⟨powerIntervalFromScaled (82236885451883549/500000000000000000:ℚ) (721356441581,724063982930), powerIntervalFromScaled (203604671491897781/1000000000000000000:ℚ) (984386617295,987643810712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (25131405544364,25237379147654), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320)⟩,⟨powerIntervalFromScaled (510423420935202219/1000000000000000000:ℚ) (3754616361037,3759860855928), powerIntervalFromScaled (280953808418416451/500000000000000000:ℚ) (4318736061248,4323906020115)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21803385246614,21881127654784), powerIntervalFromScaled (294581213117/205579776000:ℚ) (21985279974247,22064507962544)⟩,⟨powerIntervalFromScaled (160723875726181761/1000000000000000000:ℚ) (697525404524,700177014347), powerIntervalFromScaled (204746635782849447/1000000000000000000:ℚ) (992439145676,995711424784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18155016170751,18204521709914), powerIntervalFromScaled (90346919103/68526592000:ℚ) (18319715620072,18370427794563)⟩,⟨powerIntervalFromScaled (164661381015250553/1000000000000000000:ℚ) (722555303425,725265628484), powerIntervalFromScaled (204113031860118239/1000000000000000000:ℚ) (987968765928,991232681746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25590407071677,25700440110973)⟩,⟨powerIntervalFromScaled (516419555074781761/1000000000000000000:ℚ) (3819035313967,3824277087852), powerIntervalFromScaled (568339850625749447/1000000000000000000:ℚ) (4390935088294,4396087621560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (294581213117/205579776000:ℚ) (21985279974247,22064507962544), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22167996129992,22248723382171)⟩,⟨powerIntervalFromScaled (16184007180211549/100000000000000000:ℚ) (704592710431,707261026781), powerIntervalFromScaled (103106206307544107/500000000000000000:ℚ) (1002805114024,1006096675632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90346919103/68526592000:ℚ) (18319715620072,18370427794563), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719)⟩,⟨powerIntervalFromScaled (82472203015055893/500000000000000000:ℚ) (724365063788,727079585661), powerIntervalFromScaled (20471636361538451/100000000000000000:ℚ) (992225417128,995497297043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25590407071677,25700440110973), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882)⟩,⟨powerIntervalFromScaled (52235278154511549/100000000000000000:ℚ) (3883115511132,3888353042156), powerIntervalFromScaled (287354720493094107/500000000000000000:ℚ) (4462799615768,4467933124632)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22167996129992,22248723382171), powerIntervalFromScaled (296812001243/205579776000:ℚ) (22351534303889,22433774545120)⟩,⟨powerIntervalFromScaled (162862360062417269/1000000000000000000:ℚ) (711084989533,713768563843), powerIntervalFromScaled (207583906824265943/1000000000000000000:ℚ) (1012534836505,1015844357885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18485223601298,18537155195719), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18651540745567,18704704588254)⟩,⟨powerIntervalFromScaled (165323088862334057/1000000000000000000:ℚ) (726788711956,729508844129), powerIntervalFromScaled (205414892806982731/1000000000000000000:ℚ) (997160868855,1000441950259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882), powerIntervalFromScaled (31832944913/20557977600:ℚ) (26053926277658,26168097196199)⟩,⟨powerIntervalFromScaled (528222899428817269/1000000000000000000:ℚ) (3946842058039,3952073875279), powerIntervalFromScaled (581016171932165943/1000000000000000000:ℚ) (4534314182499,4539427123016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (296812001243/205579776000:ℚ) (22351534303889,22433774545120), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22535895084180,22619662080943)⟩,⟨powerIntervalFromScaled (163790512150978687/1000000000000000000:ℚ) (716995576766,719692968319), powerIntervalFromScaled (208860873116595739/1000000000000000000:ℚ) (1021620384815,1024946556374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18651540745567,18704704588254), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18818667681921,18873076644832)⟩,⟨powerIntervalFromScaled (165797670494504261/1000000000000000000:ℚ) (729829712865,732556868073), powerIntervalFromScaled (206208843681221313/1000000000000000000:ℚ) (1002779833557,1006071348326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (26053926277658,26168097196199), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988)⟩,⟨powerIntervalFromScaled (534029709527878687/1000000000000000000:ℚ) (4010200312427,4015424995481), powerIntervalFromScaled (587259829321095739/1000000000000000000:ℚ) (4605463571316,4610554453993)⟩⟩])

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22535895084180,22619662080943), powerIntervalFromScaled (299042789369/205579776000:ℚ) (22721079057317,22806386617302)⟩,⟨powerIntervalFromScaled (164624301514370353/1000000000000000000:ℚ) (722318309367,725028084361), powerIntervalFromScaled (105021534063715417/500000000000000000:ℚ) (1030054284814,1033395809086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18818667681921,18873076644832), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18986605037329,19042272035922)⟩,⟨powerIntervalFromScaled (83184195005284583/500000000000000000:ℚ) (733492008303,736227597380), powerIntervalFromScaled (207098438711529647/1000000000000000000:ℚ) (1009087437734,1012390611009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26521970203623,26640357944246)⟩,⟨powerIntervalFromScaled (539773014334470353/1000000000000000000:ℚ) (4073175878197,4078392056772), powerIntervalFromScaled (296720100410915417/500000000000000000:ℚ) (4676232803418,4681300192807)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (299042789369/205579776000:ℚ) (22721079057317,22806386617302), powerIntervalFromScaled (599200972801/411159552000:ℚ) (22813979923984,22900062956312)⟩,⟨powerIntervalFromScaled (87137616043854351/500000000000000000:ℚ) (784816163858,787667256988), powerIntervalFromScaled (100870834011938249/500000000000000000:ℚ) (971293939990,974526404353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18986605037329,19042272035922), powerIntervalFromScaled (36808004079/27410636800:ℚ) (19070877817541,19127178690836)⟩,⟨powerIntervalFromScaled (87773379261861751/500000000000000000:ℚ) (793170772550,796040205371), powerIntervalFromScaled (99586084955545649/500000000000000000:ℚ) (953326662108,956524779592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26521970203623,26640357944246), powerIntervalFromScaled (21438513921/13705318400:ℚ) (26639688993337,26759143332590)⟩,⟨powerIntervalFromScaled (277182173359154351/500000000000000000:ℚ) (4234545853343,4239733958263), powerIntervalFromScaled (293824852825838249/500000000000000000:ℚ) (4609917900504,4615007349910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (599200972801/411159552000:ℚ) (22813979923984,22900062956312), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22907086807979,22993948779980)⟩,⟨powerIntervalFromScaled (174653590039458111/1000000000000000000:ℚ) (787299278852,790155836016), powerIntervalFromScaled (101114299084953279/500000000000000000:ℚ) (974710644757,977949586648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36808004079/27410636800:ℚ) (19070877817541,19127178690836), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818)⟩,⟨powerIntervalFromScaled (87968568423146721/500000000000000000:ℚ) (795741325193,798616375442), powerIntervalFromScaled (199656620604841889/1000000000000000000:ℚ) (956706144874,959910759337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21438513921/13705318400:ℚ) (26639688993337,26759143332590), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921)⟩,⟨powerIntervalFromScaled (557224496974758111/1000000000000000000:ℚ) (4266406732604,4271588248263), powerIntervalFromScaled (295327711832003279/500000000000000000:ℚ) (4644303441371,4649381620637)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22907086807979,22993948779980), powerIntervalFromScaled (601431760927/411159552000:ℚ) (23000399782110,23088044166238)⟩,⟨powerIntervalFromScaled (35001650524262247/200000000000000000:ℚ) (789629115669,792490789413), powerIntervalFromScaled (50672919410644103/250000000000000000:ℚ) (977963480500,981208573360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19155353436697,19212291429818), powerIntervalFromScaled (184783616437/137053184000:ℚ) (19240031972590,19297610336069)⟩,⟨powerIntervalFromScaled (44087926343580897/250000000000000000:ℚ) (798474017720,801355026717), powerIntervalFromScaled (40033016901377753/200000000000000000:ℚ) (960257170993,963468593861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921), powerIntervalFromScaled (322877012689/205579776000:ℚ) (26875976705184,26997579167635)⟩,⟨powerIntervalFromScaled (112013736850702247/200000000000000000:ℚ) (4298163928942,4303338539472), powerIntervalFromScaled (148411294445569103/250000000000000000:ℚ) (4678585711833,4683652293793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (601431760927/411159552000:ℚ) (23000399782110,23088044166238), powerIntervalFromScaled (60254715499/41115955200:ℚ) (23093918919078,23182349192900)⟩,⟨powerIntervalFromScaled (175339192104593717/1000000000000000000:ℚ) (791805056955,794671500441), powerIntervalFromScaled (203130876790405893/1000000000000000000:ℚ) (981051709451,984302627723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (184783616437/137053184000:ℚ) (19240031972590,19297610336069), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19324913502887,19383135492653)⟩,⟨powerIntervalFromScaled (176790493234294107/1000000000000000000:ℚ) (801369552758,804256861018), powerIntervalFromScaled (200697588847406283/1000000000000000000:ℚ) (963980509571,967199051087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322877012689/205579776000:ℚ) (26875976705184,26997579167635), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26994545844477,27117229846941)⟩,⟨powerIntervalFromScaled (562896884411993717/1000000000000000000:ℚ) (4329815724523,4334983120231), powerIntervalFromScaled (596618942194505893/1000000000000000000:ℚ) (4712762931976,4717817595989)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (60254715499/41115955200:ℚ) (23093918919078,23182349192900), powerIntervalFromScaled (35509561709/24185856000:ℚ) (23187644291473,23276863937669)⟩,⟨powerIntervalFromScaled (175646380867323729/1000000000000000000:ℚ) (793826515259,796697382203), powerIntervalFromScaled (203546166075650117/1000000000000000000:ℚ) (983974622139,987231041197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19324913502887,19383135492653), powerIntervalFromScaled (185527212479/137053184000:ℚ) (19409998105128,19468866982501)⟩,⟨powerIntervalFromScaled (177253529441149883/1000000000000000000:ℚ) (804428661720,807322608870), powerIntervalFromScaled (201254160751776271/1000000000000000000:ℚ) (967876955855,971102925000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26994545844477,27117229846941), powerIntervalFromScaled (324176316563/205579776000:ℚ) (27113398650494,27237169188862)⟩,⟨powerIntervalFromScaled (565709073407223729/1000000000000000000:ℚ) (4361360415517,4366520292865), powerIntervalFromScaled (599576691194950117/1000000000000000000:ℚ) (4746833335726,4751875767641)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (35509561709/24185856000:ℚ) (23187644291473,23276863937669), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23281575971777,23371588478129)⟩,⟨powerIntervalFromScaled (8796489569645491/50000000000000000:ℚ) (795692932986,798567877593), powerIntervalFromScaled (203937516071920717/1000000000000000000:ℚ) (986731537318,989993133403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185527212479/137053184000:ℚ) (19409998105128,19468866982501), powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413)⟩,⟨powerIntervalFromScaled (177740842899679283/1000000000000000000:ℚ) (807652104729,810553029433), powerIntervalFromScaled (10091741362079509/50000000000000000:ℚ) (971947331149,975181035563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324176316563/205579776000:ℚ) (27113398650494,27237169188862), powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232)⟩,⟨powerIntervalFromScaled (28425261364750491/50000000000000000:ℚ) (4392796311963,4397948373532), powerIntervalFromScaled (602518399182220717/1000000000000000000:ℚ) (4780795170687,4785825062819)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23281575971777,23371588478129), powerIntervalFromScaled (605893337179/411159552000:ℚ) (23375714032364,23466522891752)⟩,⟨powerIntervalFromScaled (88094698134887151/500000000000000000:ℚ) (797403782370,800282459268), powerIntervalFromScaled (204304897464434767/1000000000000000000:ℚ) (989321801934,992588252084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19495285856727,19554804888413), powerIntervalFromScaled (186270808521/137053184000:ℚ) (19580776834975,19640949293053)⟩,⟨powerIntervalFromScaled (178252462405465233/1000000000000000000:ℚ) (811040670535,813948910418), powerIntervalFromScaled (101219807617612849/500000000000000000:ℚ) (976192482717,979434228617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232), powerIntervalFromScaled (108491873479/68526592000:ℚ) (27351955695079,27477914323702)⟩,⟨powerIntervalFromScaled (285642661114737151/500000000000000000:ℚ) (4424121737619,4429265692088), powerIntervalFromScaled (605444040659434767/1000000000000000000:ℚ) (4814646698018,4819663749122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (605893337179/411159552000:ℚ) (23375714032364,23466522891752), powerIntervalFromScaled (303504365621/205579776000:ℚ) (23470058545498,23561667255895)⟩,⟨powerIntervalFromScaled (4410629204755639/25000000000000000:ℚ) (798958565450,801840629629), powerIntervalFromScaled (25581035131129771/125000000000000000:ℚ) (991744791088,995015773070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186270808521/137053184000:ℚ) (19580776834975,19640949293053), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19666471117033,19727300278955)⟩,⟨powerIntervalFromScaled (22348552080620229/125000000000000000:ℚ) (814595176417,817511067983), powerIntervalFromScaled (5076713788716861/25000000000000000:ℚ) (980613283685,983863375788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108491873479/68526592000:ℚ) (27351955695079,27477914323702), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738)⟩,⟨powerIntervalFromScaled (14351233361543139/25000000000000000:ℚ) (4455335029820,4460470591934), powerIntervalFromScaled (76044198779167271/125000000000000000:ℚ) (4848386192297,4853390107537)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894)⟩ ![
    ⟨⟨powerIntervalFromScaled (303504365621/205579776000:ℚ) (23470058545498,23561667255895), powerIntervalFromScaled (121624825061/82231910400:ℚ) (23564609583337,23657021647802)⟩,⟨powerIntervalFromScaled (88318539975016257/500000000000000000:ℚ) (800356814070,803241920809), powerIntervalFromScaled (102483818865413441/500000000000000000:ℚ) (993999908003,997275100244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19666471117033,19727300278955), powerIntervalFromScaled (187014404563/137053184000:ℚ) (19752368779942,19813857928521)⟩,⟨powerIntervalFromScaled (89674367098636559/500000000000000000:ℚ) (818316468078,821240346631), powerIntervalFromScaled (101860831448233743/500000000000000000:ℚ) (985210632927,988469374369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738), powerIntervalFromScaled (326774924311/205579776000:ℚ) (27591648701946,27719815496621)⟩,⟨powerIntervalFromScaled (288398620170066257/500000000000000000:ℚ) (4486434539354,4491561429897), powerIntervalFromScaled (305623511306363441/500000000000000000:ℚ) (4882011941379,4887002432301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9242838687375,9246147208894), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (121624825061/82231910400:ℚ) (23564609583337,23657021647802), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23659367217932,23752586144600)⟩,⟨powerIntervalFromScaled (44206276111783271/250000000000000000:ℚ) (801598089866,804485894674), powerIntervalFromScaled (1642103508187269/8000000000000000:ℚ) (996086584005,999365665524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187014404563/137053184000:ℚ) (19752368779942,19813857928521), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021)⟩,⟨powerIntervalFromScaled (1439467548275931/8000000000000000:ℚ) (822205419532,825137619099), powerIntervalFromScaled (51099743973091729/250000000000000000:ℚ) (989985454954,993253147207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326774924311/205579776000:ℚ) (27591648701946,27719815496621), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447)⟩,⟨powerIntervalFromScaled (144882254077008271/250000000000000000:ℚ) (4517418630309,4522536576072), powerIntervalFromScaled (4912994500864869/8000000000000000:ℚ) (4915522246274,4920499030779)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493)⟩ ![
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23659367217932,23752586144600), powerIntervalFromScaled (610354913431/411159552000:ℚ) (23754331521227,23848360823308)⟩,⟨powerIntervalFromScaled (176989214681195883/1000000000000000000:ℚ) (802681984291,805572142834), powerIntervalFromScaled (205534154548675177/1000000000000000000:ℚ) (998004278520,1001286928855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19838469900615,19900622324021), powerIntervalFromScaled (37551600121/27410636800:ℚ) (19924774555845,19987593547596)⟩,⟨powerIntervalFromScaled (180542573022524823/1000000000000000000:ℚ) (826262932976,829203786225), powerIntervalFromScaled (205100517050504117/1000000000000000000:ℚ) (994938699789,998215642582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447), powerIntervalFromScaled (65614845637/41115955200:ℚ) (27832478531315,27962873629133)⟩,⟨powerIntervalFromScaled (582244638904295883/1000000000000000000:ℚ) (4548285679959,4553394413715), powerIntervalFromScaled (616985435131175177/1000000000000000000:ℚ) (4948915421026,4953878223338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9408288794328,9410897561493), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (610354913431/411159552000:ℚ) (23754331521227,23848360823308), powerIntervalFromScaled (305735153747/205579776000:ℚ) (23849502565057,23944345760829)⟩,⟨powerIntervalFromScaled (88564691876415417/500000000000000000:ℚ) (803608118629,806500286666), powerIntervalFromScaled (25722657129415721/125000000000000000:ℚ) (999752479066,1003038378205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37551600121/27410636800:ℚ) (19924774555845,19987593547596), powerIntervalFromScaled (94064899313/68526592000:ℚ) (20011282822298,20074771681256)⟩,⟨powerIntervalFromScaled (22647018865246779/125000000000000000:ℚ) (830489938658,833439776818), powerIntervalFromScaled (102913156392684583/500000000000000000:ℚ) (1000071342834,1003357834070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65614845637/41115955200:ℚ) (27832478531315,27962873629133), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410)⟩,⟨powerIntervalFromScaled (292472042380815417/500000000000000000:ℚ) (4579034078624,4584133339098), powerIntervalFromScaled (77478795649178221/125000000000000000:ℚ) (4982189792577,4987138343218)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078)⟩ ![
    ⟨⟨powerIntervalFromScaled (305735153747/205579776000:ℚ) (23849502565057,23944345760829), powerIntervalFromScaled (612585701557/411159552000:ℚ) (23944880421154,24040541033955)⟩,⟨powerIntervalFromScaled (88622792431243509/500000000000000000:ℚ) (804376144027,807269977343), powerIntervalFromScaled (206004217318126619/1000000000000000000:ℚ) (1001330701258,1004619529571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (20011282822298,20074771681256), powerIntervalFromScaled (188501596647/137053184000:ℚ) (20097994776521,20162156806879)⟩,⟨powerIntervalFromScaled (181834205389473381/1000000000000000000:ℚ) (834887394739,837846547515), powerIntervalFromScaled (103288194706706491/500000000000000000:ℚ) (1005384384736,1008680720409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410), powerIntervalFromScaled (109791177353/68526592000:ℚ) (28074446040641,28207089639829)⟩,⟨powerIntervalFromScaled (293813665303393509/500000000000000000:ℚ) (4609662229559,4614751761399), powerIntervalFromScaled (622659077905526619/1000000000000000000:ℚ) (5015343700657,5020277736417)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9575341318085,9577230193078), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (612585701557/411159552000:ℚ) (23944880421154,24040541033955), powerIntervalFromScaled (30685054781/20557977600:ℚ) (24040465161142,24136946719364)⟩,⟨powerIntervalFromScaled (88668895655075261/500000000000000000:ℚ) (804985741543,807880895880), powerIntervalFromScaled (41240601367454527/200000000000000000:ℚ) (1002738488828,1006029926992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188501596647/137053184000:ℚ) (20097994776521,20162156806879), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217)⟩,⟨powerIntervalFromScaled (36503352895485473/200000000000000000:ℚ) (839456287131,842425082626), powerIntervalFromScaled (103675386576574739/500000000000000000:ℚ) (1010878851238,1014185325351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (28074446040641,28207089639829), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760)⟩,⟨powerIntervalFromScaled (295147176629425261/500000000000000000:ℚ) (4640168548823,4645248102568), powerIntervalFromScaled (125094309695374527/200000000000000000:ℚ) (5048375497665,5053294761573)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574)⟩ ![
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (24040465161142,24136946719364), powerIntervalFromScaled (614816489683/411159552000:ℚ) (24136256856540,24233562893626)⟩,⟨powerIntervalFromScaled (88702988247140297/500000000000000000:ℚ) (805436622194,808332753182), powerIntervalFromScaled (41275519427571943/200000000000000000:ℚ) (1003975413647,1007269142578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20184910494934,20249749006217), powerIntervalFromScaled (189245192689/137053184000:ℚ) (20272030053839,20337548360890)⟩,⟨powerIntervalFromScaled (36644771227148057/200000000000000000:ℚ) (844197629347,847176393978), powerIntervalFromScaled (104074745063259703/500000000000000000:ℚ) (1016555793038,1019872697518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760), powerIntervalFromScaled (330672835933/205579776000:ℚ) (28317552084630,28452464444392)⟩,⟨powerIntervalFromScaled (296472564814540297/500000000000000000:ℚ) (4670551465161,4675620797217), powerIntervalFromScaled (125653550442891943/200000000000000000:ℚ) (5081283548555,5086187789848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9743998824599,9745147510574), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (614816489683/411159552000:ℚ) (24136256856540,24233562893626), powerIntervalFromScaled (307965941873/205579776000:ℚ) (24232255578763,24330389633196)⟩,⟨powerIntervalFromScaled (2772658029857331/15625000000000000:ℚ) (805728527018,808625290108), powerIntervalFromScaled (206527959868395369/1000000000000000000:ℚ) (1005041075756,1008336776531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189245192689/137053184000:ℚ) (20272030053839,20337548360890), powerIntervalFromScaled (1115394063/806195200:ℚ) (20359353529414,20425554952393)⟩,⟨powerIntervalFromScaled (183955508211904631/1000000000000000000:ℚ) (849112462326,852101520740), powerIntervalFromScaled (6530392698725963/31250000000000000:ℚ) (1022416285622,1025743910239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (28317552084630,28452464444392), powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736)⟩,⟨powerIntervalFromScaled (2326482955936989/3906250000000000:ℚ) (4700809419894,4705868292496), powerIntervalFromScaled (631047664522395369/1000000000000000000:ℚ) (5114066230723,5118955204820)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424)⟩ ![
    ⟨⟨powerIntervalFromScaled (307965941873/205579776000:ℚ) (24232255578763,24330389633196), powerIntervalFromScaled (617047277809/411159552000:ℚ) (24328461399118,24427427014420)⟩,⟨powerIntervalFromScaled (11091886072096309/62500000000000000:ℚ) (805861227152,808758277546), powerIntervalFromScaled (206654066780383797/1000000000000000000:ℚ) (1005935103403,1009232457195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20359353529414,20425554952393), powerIntervalFromScaled (189988788731/137053184000:ℚ) (20446880997718,20513768862090)⟩,⟨powerIntervalFromScaled (184711748452616203/1000000000000000000:ℚ) (854201854264,857201529256), powerIntervalFromScaled (13113751736334941/62500000000000000:ℚ) (1028461429108,1031800061389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736), powerIntervalFromScaled (331972139807/205579776000:ℚ) (28561797515265,28698998955622)⟩,⟨powerIntervalFromScaled (37387365726540059/62500000000000000:ℚ) (4730940866803,4735989047995), powerIntervalFromScaled (633811260900583797/1000000000000000000:ℚ) (5146721933894,5151595402363)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914263863521,9914651905424), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (617047277809/411159552000:ℚ) (24328461399118,24427427014420), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (88733069955787231/500000000000000000:ℚ) (805834523911,808731516494), powerIntervalFromScaled (206755889728000351/1000000000000000000:ℚ) (1006657153098,1009955841100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189988788731/137053184000:ℚ) (20446880997718,20513768862090), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (185492604503599649/1000000000000000000:ℚ) (859466900424,862477512852), powerIntervalFromScaled (105345950114212769/500000000000000000:ℚ) (1034692348078,1038042273221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (28561797515265,28698998955622), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (300399875763137231/500000000000000000:ℚ) (4760944272017,4765981535614), powerIntervalFromScaled (636558516944800351/1000000000000000000:ℚ) (5179249060025,5184106790556)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T25Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T25Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T25Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T25Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T25Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T25Pack4Fast.wy smallRowParametersB9T25Pack4Fast.wz smallRowParametersB9T25Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(409375663/642436800:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7527935273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3498583273129/8000000000000:ℚ)):ℝ)*|v|^p+(((8473/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(409375663/642436800:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8164996273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2462564273129/8000000000000:ℚ)):ℝ)*|v|^p+(((36257/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6742091273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6464091273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-237793/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T23Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T24Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB9T25Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
