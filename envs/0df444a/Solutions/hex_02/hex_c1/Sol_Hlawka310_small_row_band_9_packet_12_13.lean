-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_12_13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:00:17.124155+00:00
-- url     : https://prove2.me/submissions/bf644f0a-c7ff-4ac2-a875-77390b6e775b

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

def smallRowParametersB9T12Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5911418273129/8000000000000:ℚ),(5062090273129/8000000000000:ℚ),(8919/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (747574441/6424368000:ℚ) (88066933827,89981791536)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (371798021/2141456000:ℚ) (212380882109,216132183554)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (88066933827,89981791536), powerIntervalFromScaled (2978362567/12848736000:ℚ) (401104699037,407011404423)⟩,⟨powerIntervalFromScaled (121601167179715771/250000000000000000:ℚ) (3500050625072,3505290194100), powerIntervalFromScaled (358950242555747427/500000000000000000:ℚ) (6170781354295,6175027619531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273), powerIntervalFromScaled (2782517559/8565824000:ℚ) (842696687899,852225646104)⟩,⟨powerIntervalFromScaled (110470811137690771/250000000000000000:ℚ) (3043319187310,3048482358252), powerIntervalFromScaled (346085649627347427/500000000000000000:ℚ) (5851291780232,5855761767929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/2141456000:ℚ) (212380882109,216132183554), powerIntervalFromScaled (3714001811/12848736000:ℚ) (651868134345,660009116921)⟩,⟨powerIntervalFromScaled (115276224367265771/250000000000000000:ℚ) (3238050608507,3243257511947), powerIntervalFromScaled (352734545141647427/500000000000000000:ℚ) (6015751081316,6020108925810)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (401104699037,407011404423), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (313097903839229513/500000000000000000:ℚ) (5056892748863,5061808153847), powerIntervalFromScaled (842151738915596209/1000000000000000000:ℚ) (7786136556473,7788913348440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (842696687899,852225646104), powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877)⟩,⟨powerIntervalFromScaled (282399760660979513/500000000000000000:ℚ) (4351149998530,4356312345118), powerIntervalFromScaled (797992540029396209/1000000000000000000:ℚ) (7198623160445,7201995499983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/12848736000:ℚ) (651868134345,660009116921), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (293527394759229513/500000000000000000:ℚ) (4603121537414,4608213171227), powerIntervalFromScaled (817075395384796209/1000000000000000000:ℚ) (7450736073349,7453860901955)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1163218805182,1174649797533)⟩,⟨powerIntervalFromScaled (190772535944691113/250000000000000000:ℚ) (6744620343737,6748406388233), powerIntervalFromScaled (16343275107889247/20000000000000000:ℚ) (7451909754398,7455033402025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877), powerIntervalFromScaled (927505853/2015488000:ℚ) (1813260381927,1827388166695)⟩,⟨powerIntervalFromScaled (174454076715641113/250000000000000000:ℚ) (5920931333757,5925354627828), powerIntervalFromScaled (15121263053517247/20000000000000000:ℚ) (6654342313692,6658205527256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (7424025223/17131648000:ℚ) (1588724715214,1602065428714)⟩,⟨powerIntervalFromScaled (180087145165166113/250000000000000000:ℚ) (6201456640754,6205680166502), powerIntervalFromScaled (15564527293329247/20000000000000000:ℚ) (6940370009975,6943982849918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1163218805182,1174649797533), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766)⟩,⟨powerIntervalFromScaled (775018848476418721/1000000000000000000:ℚ) (6898742259602,6902392598523), powerIntervalFromScaled (207103577646012687/250000000000000000:ℚ) (7601822524909,7604793178513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1813260381927,1827388166695), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330)⟩,⟨powerIntervalFromScaled (706021980520018721/1000000000000000000:ℚ) (6022619789215,6026972809496), powerIntervalFromScaled (190852538227387687/250000000000000000:ℚ) (6748740675426,6752523156663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7424025223/17131648000:ℚ) (1588724715214,1602065428714), powerIntervalFromScaled (698684981/1511616000:ℚ) (1830829243260,1845013046014)⟩,⟨powerIntervalFromScaled (728627522751618721/1000000000000000000:ℚ) (6305546433837,6309691194106), powerIntervalFromScaled (196465929895212687/250000000000000000:ℚ) (7039804372852,7043326206054)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766), powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427)⟩,⟨powerIntervalFromScaled (156526933810298619/200000000000000000:ℚ) (6997709728007,7001270333796), powerIntervalFromScaled (835392765452296449/1000000000000000000:ℚ) (7695278950424,7698152091915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792)⟩,⟨powerIntervalFromScaled (142015360722998619/200000000000000000:ℚ) (6073068979704,6077386226167), powerIntervalFromScaled (766636717648696449/1000000000000000000:ℚ) (6790328893667,6794075209314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698684981/1511616000:ℚ) (1830829243260,1845013046014), powerIntervalFromScaled (25238503039/51394944000:ℚ) (2091775293070,2106704374661)⟩,⟨powerIntervalFromScaled (146509408985618619/200000000000000000:ℚ) (6355015007267,6359121474173), powerIntervalFromScaled (789176966507296449/1000000000000000000:ℚ) (7083078791559,7086560391995)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1711335212353,1725122450208)⟩,⟨powerIntervalFromScaled (798341227397440109/1000000000000000000:ℚ) (7203205388615,7206573340405), powerIntervalFromScaled (825861636457877007/1000000000000000000:ℚ) (7567726302369,7570732125730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2452159360882,2467876766323)⟩,⟨powerIntervalFromScaled (724065795785940109/1000000000000000000:ℚ) (6248125389509,6252313905849), powerIntervalFromScaled (753513263733677007/1000000000000000000:ℚ) (6621677501911,6625568208770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25238503039/51394944000:ℚ) (2091775293070,2106704374661), powerIntervalFromScaled (51960219763/102789888000:ℚ) (2229386105209,2244647165023)⟩,⟨powerIntervalFromScaled (746388755915940109/1000000000000000000:ℚ) (6530678123667,6534644209447), powerIntervalFromScaled (775931421696677007/1000000000000000000:ℚ) (6910577815346,6914217528887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1711335212353,1725122450208), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588)⟩,⟨powerIntervalFromScaled (199713699155529523/250000000000000000:ℚ) (7209956053871,7213317533949), powerIntervalFromScaled (103277780054927571/125000000000000000:ℚ) (7572539996589,7575540867928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2452159360882,2467876766323), powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427)⟩,⟨powerIntervalFromScaled (180726209934554523/250000000000000000:ℚ) (6233538086865,6237737599633), powerIntervalFromScaled (94017478198315071/125000000000000000:ℚ) (6604104256611,6608009659668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51960219763/102789888000:ℚ) (2229386105209,2244647165023), powerIntervalFromScaled (2226809727/4282912000:ℚ) (2371792595038,2387356461018)⟩,⟨powerIntervalFromScaled (186256678394779523/250000000000000000:ℚ) (6513326132087,6517306387136), powerIntervalFromScaled (96802143894227571/125000000000000000:ℚ) (6890942067384,6894599393134)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099)⟩,⟨powerIntervalFromScaled (798299534634678621/1000000000000000000:ℚ) (7202657440667,7206025917367), powerIntervalFromScaled (12898708101105857/15625000000000000:ℚ) (7563130905129,7566141451875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362)⟩,⟨powerIntervalFromScaled (720718867708378621/1000000000000000000:ℚ) (6206100585644,6210320649996), powerIntervalFromScaled (11714740912424607/15625000000000000:ℚ) (6573477126467,6577407983230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/4282912000:ℚ) (2371792595038,2387356461018), powerIntervalFromScaled (54926647133/102789888000:ℚ) (2519021836758,2534857823111)⟩,⟨powerIntervalFromScaled (742585333233478621/1000000000000000000:ℚ) (6482259958917,6486265417432), powerIntervalFromScaled (6029890323554491/7812500000000000:ℚ) (6857382425087,6861069667494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085)⟩,⟨powerIntervalFromScaled (796677335962184417/1000000000000000000:ℚ) (7181347811834,7184736656159), powerIntervalFromScaled (823748958259462577/1000000000000000000:ℚ) (7539543498347,7542578226831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481)⟩,⟨powerIntervalFromScaled (717510519222584417/1000000000000000000:ℚ) (6165899382897,6170149247123), powerIntervalFromScaled (746326945617362577/1000000000000000000:ℚ) (6529890366453,6533857096922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54926647133/102789888000:ℚ) (2519021836758,2534857823111), powerIntervalFromScaled (28204930409/51394944000:ℚ) (2671100309839,2687176243350)⟩,⟨powerIntervalFromScaled (739066753435684417/1000000000000000000:ℚ) (6437568598901,6441609942689), powerIntervalFromScaled (768160209309462577/1000000000000000000:ℚ) (6809993478022,6813722566715)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706)⟩,⟨powerIntervalFromScaled (79399032089731873/100000000000000000:ℚ) (7146094054519,7149516396422), powerIntervalFromScaled (205229875081902863/250000000000000000:ℚ) (7501850641355,7504923794259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3039745033088,3056243112114)⟩,⟨powerIntervalFromScaled (71328263225651873/100000000000000000:ℚ) (6113048430372,6117336903103), powerIntervalFromScaled (185473383235752863/250000000000000000:ℚ) (6473465381297,6477477936252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28204930409/51394944000:ℚ) (2671100309839,2687176243350), powerIntervalFromScaled (19297691501/34263296000:ℚ) (2828053927639,2844336172861)⟩,⟨powerIntervalFromScaled (73447332618181873/100000000000000000:ℚ) (6379371113291,6383458524572), powerIntervalFromScaled (190855622642827863/250000000000000000:ℚ) (6748899546869,6752681890642)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836)⟩,⟨powerIntervalFromScaled (395120422395306591/500000000000000000:ℚ) (7096991759958,7100460345268), powerIntervalFromScaled (81703154903743903/100000000000000000:ℚ) (7450153686293,7453279100810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3039745033088,3056243112114), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265)⟩,⟨powerIntervalFromScaled (354019127173856591/500000000000000000:ℚ) (6047689321612,6052024639841), powerIntervalFromScaled (73644654140783903/100000000000000000:ℚ) (6404350918000,6408418648166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19297691501/34263296000:ℚ) (2828053927639,2844336172861), powerIntervalFromScaled (14844072047/25697472000:ℚ) (2989908063925,3006361547331)⟩,⟨powerIntervalFromScaled (364403813570556591/500000000000000000:ℚ) (6307816886906,6311959901695), powerIntervalFromScaled (75761565195273903/100000000000000000:ℚ) (6674254938890,6678101280340)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000)⟩,⟨powerIntervalFromScaled (192546030376544511/250000000000000000:ℚ) (6836144831327,6839850885201), powerIntervalFromScaled (205207619432765939/250000000000000000:ℚ) (7500665680745,7503740037245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224)⟩,⟨powerIntervalFromScaled (171283072195944511/250000000000000000:ℚ) (5764817896810,5769344221356), powerIntervalFromScaled (184683018605865939/250000000000000000:ℚ) (6433322712762,6437367442888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14844072047/25697472000:ℚ) (2989908063925,3006361547331), powerIntervalFromScaled (10390452593/17131648000:ℚ) (3328416835255,3345101937084)⟩,⟨powerIntervalFromScaled (176222463774444511/250000000000000000:ℚ) (6008557718933,6012920603688), powerIntervalFromScaled (189871324335115939/250000000000000000:ℚ) (6698260075297,6702085964598)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000), powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898)⟩,⟨powerIntervalFromScaled (47276671514499301/62500000000000000:ℚ) (6659004129377,6662863400546), powerIntervalFromScaled (806668057816115623/1000000000000000000:ℚ) (7312902338140,7316164016019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227)⟩,⟨powerIntervalFromScaled (41794830462443051/62500000000000000:ℚ) (5564736805764,5569386352216), powerIntervalFromScaled (721682594248815623/1000000000000000000:ℚ) (6218192243222,6222403271768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10390452593/17131648000:ℚ) (3328416835255,3345101937084), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821)⟩,⟨powerIntervalFromScaled (42952161277480551/62500000000000000:ℚ) (5790602156458,5795111874846), powerIntervalFromScaled (741433991009415623/1000000000000000000:ℚ) (6467625479676,6471642737514)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374)⟩,⟨powerIntervalFromScaled (312414116700173787/500000000000000000:ℚ) (5040813920734,5045736593427), powerIntervalFromScaled (102068136347520371/125000000000000000:ℚ) (7443693284836,7446825194497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5435258634567,5450342059269)⟩,⟨powerIntervalFromScaled (264247916205423787/500000000000000000:ℚ) (3949812946428,3955044461344), powerIntervalFromScaled (91107914069832871/125000000000000000:ℚ) (6308518926802,6312661401640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3686819717233,3703579448821), powerIntervalFromScaled (9646856551/12848736000:ℚ) (5322993213010,5338271505173)⟩,⟨powerIntervalFromScaled (269851443910223787/500000000000000000:ℚ) (4072405084897,4077621375992), powerIntervalFromScaled (93422882562045371/125000000000000000:ℚ) (6543354386510,6547310079620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (340313574787962769/500000000000000000:ℚ) (5709684763245,5714246043933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5435258634567,5450342059269), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (192823586526867907/500000000000000000:ℚ) (2495950015090,2500891018016), powerIntervalFromScaled (292082068271762769/500000000000000000:ℚ) (4570143304040,4575245333989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/12848736000:ℚ) (5322993213010,5338271505173), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (192823586526867907/500000000000000000:ℚ) (2495950015090,2500891018016), powerIntervalFromScaled (297695339349612769/500000000000000000:ℚ) (4698637152708,4703696785476)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (407138696067/625000000000:ℚ) (5356338435819,5361105426250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7387961249153/10000000000000:ℚ) (6434135217712,6438179300128)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796)⟩,⟨powerIntervalFromScaled (79700865214579513/500000000000000000:ℚ) (689183067370,691814824901), powerIntervalFromScaled (678018513598896209/1000000000000000000:ℚ) (5677836742135,5682417870493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843)⟩,⟨powerIntervalFromScaled (121948577248279513/500000000000000000:ℚ) (1280537958354,1284293662999), powerIntervalFromScaled (748562302403596209/1000000000000000000:ℚ) (6558398376637,6562341690525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (1090949333/755808000:ℚ) (22339367959426,22421507692563)⟩,⟨powerIntervalFromScaled (165318606993329513/500000000000000000:ℚ) (1994700232286,1999287486547), powerIntervalFromScaled (869032978075596209/1000000000000000000:ℚ) (8150775511546,8153150616003)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543)⟩,⟨powerIntervalFromScaled (420376337541082697/1000000000000000000:ℚ) (2829981440346,2835076257275), powerIntervalFromScaled (357532730624247427/500000000000000000:ℚ) (6135317398456,6139589682324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435)⟩,⟨powerIntervalFromScaled (490365129083682697/1000000000000000000:ℚ) (3541639219208,3546881346966), powerIntervalFromScaled (388343758568847427/500000000000000000:ℚ) (6920388759452,6924019643334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090949333/755808000:ℚ) (22339367959426,22421507692563), powerIntervalFromScaled (38575491007/25697472000:ℚ) (24342328779368,24441414402866)⟩,⟨powerIntervalFromScaled (609863740770982697/1000000000000000000:ℚ) (4865927173997,4870924127696), powerIntervalFromScaled (457734309390397427/500000000000000000:ℚ) (8792837777374,8794449748153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786)⟩,⟨powerIntervalFromScaled (126809277695290771/250000000000000000:ℚ) (3720524596605,3725769895949), powerIntervalFromScaled (823588798457769573/1000000000000000000:ℚ) (7537408335597,7540445247864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049)⟩,⟨powerIntervalFromScaled (142087591830740771/250000000000000000:ℚ) (4391053440589,4396205943893), powerIntervalFromScaled (875172440484069573/1000000000000000000:ℚ) (8234786989373,8237066216872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38575491007/25697472000:ℚ) (24342328779368,24441414402866), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839)⟩,⟨powerIntervalFromScaled (176489671774490771/250000000000000000:ℚ) (6021833353042,6026186926240), powerIntervalFromScaled (1033454564863069573/1000000000000000000:ℚ) (10490289494493,10491006010021)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25395810600191,25504117946192)⟩,⟨powerIntervalFromScaled (81430357034524653/125000000000000000:ℚ) (5356589269214,5361356125139), powerIntervalFromScaled (102982861745321549/125000000000000000:ℚ) (7541062542129,7544095716455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261)⟩,⟨powerIntervalFromScaled (87822658120987153/125000000000000000:ℚ) (5979914796590,5984297629161), powerIntervalFromScaled (108750539671184049/125000000000000000:ℚ) (8164049180766,8166409218483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839), powerIntervalFromScaled (81600623069/51394944000:ℚ) (27522826987741,27650358778320)⟩,⟨powerIntervalFromScaled (107433457079887153/125000000000000000:ℚ) (8020424659699,8022946080936), powerIntervalFromScaled (129810872146921549/125000000000000000:ℚ) (10564673497310,10565501618264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25395810600191,25504117946192), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884)⟩,⟨powerIntervalFromScaled (696237380067241411/1000000000000000000:ℚ) (5901426916863,5905863406910), powerIntervalFromScaled (874591753844404101/1000000000000000000:ℚ) (8226829403460,8229117764943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252)⟩,⟨powerIntervalFromScaled (741972144119541411/1000000000000000000:ℚ) (6474464544921,6478476294497), powerIntervalFromScaled (915006749981204101/1000000000000000000:ℚ) (8786376762208,8787996753160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81600623069/51394944000:ℚ) (27522826987741,27650358778320), powerIntervalFromScaled (41541918377/25697472000:ℚ) (28630277730849,28768122702753)⟩,⟨powerIntervalFromScaled (908939018822241411/1000000000000000000:ℚ) (8701634587186,8703359142329), powerIntervalFromScaled (1093991804531304101/1000000000000000000:ℚ) (11395876553898,11398001551093)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300)⟩,⟨powerIntervalFromScaled (740626256056895951/1000000000000000000:ℚ) (6457364714232,6461390216893), powerIntervalFromScaled (462478206381170529/500000000000000000:ℚ) (8925889928690,8927335244425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388)⟩,⟨powerIntervalFromScaled (780677838638695951/1000000000000000000:ℚ) (6972238581149,6975822473014), powerIntervalFromScaled (479679581535570529/500000000000000000:ℚ) (9413550963945,9414361637981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41541918377/25697472000:ℚ) (28630277730849,28768122702753), powerIntervalFromScaled (28189016813/17131648000:ℚ) (29761507234982,29910090672874)⟩,⟨powerIntervalFromScaled (958021212707395951/1000000000000000000:ℚ) (9394433931363,9395270173788), powerIntervalFromScaled (574574912209870529/500000000000000000:ℚ) (12241104040734,12244636695441)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300), powerIntervalFromScaled (54910733537/34263296000:ℚ) (28091411062621,28224212672085)⟩,⟨powerIntervalFromScaled (25536480874847643/31250000000000000:ℚ) (7451958007269,7455081606337), powerIntervalFromScaled (229683559731650219/250000000000000000:ℚ) (8838562508420,8840117527455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611)⟩,⟨powerIntervalFromScaled (26601710891791393/31250000000000000:ℚ) (7909030819551,7911674890981), powerIntervalFromScaled (237505797444800219/250000000000000000:ℚ) (9280410299310,9281397890842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28189016813/17131648000:ℚ) (29761507234982,29910090672874), powerIntervalFromScaled (170617314563/102789888000:ℚ) (30336064092365,30490178038221)⟩,⟨powerIntervalFromScaled (16238623421222259/15625000000000000:ℚ) (10576290211128,10577135829453), powerIntervalFromScaled (286332693885050219/250000000000000000:ℚ) (12181975372355,12185406770151)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (28091411062621,28224212672085), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542)⟩,⟨powerIntervalFromScaled (839692887624490937/1000000000000000000:ℚ) (7753044729389,7755856789092), powerIntervalFromScaled (942977504276043821/1000000000000000000:ℚ) (9180326030971,9181444827088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790)⟩,⟨powerIntervalFromScaled (870692285065090937/1000000000000000000:ℚ) (8173454579409,8175803922605), powerIntervalFromScaled (971080611300843821/1000000000000000000:ℚ) (9581550161712,9582133778927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170617314563/102789888000:ℚ) (30336064092365,30490178038221), powerIntervalFromScaled (21512566031/12848736000:ℚ) (30916595581356,31076348499888)⟩,⟨powerIntervalFromScaled (1064158190598890937/1000000000000000000:ℚ) (10946662638043,10948075572468), powerIntervalFromScaled (1171981421510643821/1000000000000000000:ℚ) (12596454738144,12600604456303)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542), powerIntervalFromScaled (167698627981/102789888000:ℚ) (29211123803501,29354457361368)⟩,⟨powerIntervalFromScaled (862112358157102219/1000000000000000000:ℚ) (8056399252934,8058880592444), powerIntervalFromScaled (967120778851261673/1000000000000000000:ℚ) (9524691182412,9525352119491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441)⟩,⟨powerIntervalFromScaled (889952981673102219/1000000000000000000:ℚ) (8438145304297,8440187425734), powerIntervalFromScaled (991965804958561673/1000000000000000000:ℚ) (9883187203830,9883352676667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21512566031/12848736000:ℚ) (30916595581356,31076348499888), powerIntervalFromScaled (3403602783/2015488000:ℚ) (31503111535860,31668612597732)⟩,⟨powerIntervalFromScaled (1088942424634402219/1000000000000000000:ℚ) (11319450256731,11321452293635), powerIntervalFromScaled (1198536302487661673/1000000000000000000:ℚ) (13013728295405,13018620871256)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (29211123803501,29354457361368), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158)⟩,⟨powerIntervalFromScaled (88442445472751549/100000000000000000:ℚ) (8361898992098,8364030839585), powerIntervalFromScaled (991162593044249447/1000000000000000000:ℚ) (9871532621223,9871714496126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866)⟩,⟨powerIntervalFromScaled (90903531358391549/100000000000000000:ℚ) (8702977432010,8704700339333), powerIntervalFromScaled (1012677110215049447/1000000000000000000:ℚ) (10184924381649,10185190686203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3403602783/2015488000:ℚ) (31503111535860,31668612597732), powerIntervalFromScaled (87533477809/51394944000:ℚ) (32095621721368,32266980799187)⟩,⟨powerIntervalFromScaled (111362322796341549/100000000000000000:ℚ) (11694534892433,11697147373107), powerIntervalFromScaled (1224993919447149447/1000000000000000000:ℚ) (13433674207377,13439333710739)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30354656778126,30508950534629)⟩,⟨powerIntervalFromScaled (906627858440078687/1000000000000000000:ℚ) (8669424608416,8671188600332), powerIntervalFromScaled (1015101505775165943/1000000000000000000:ℚ) (10220410110196,10220728068183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030)⟩,⟨powerIntervalFromScaled (927937783680478687/1000000000000000000:ℚ) (8967828355301,8969220553832), powerIntervalFromScaled (1033212896815265943/1000000000000000000:ℚ) (10486721538132,10487432719217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87533477809/51394944000:ℚ) (32095621721368,32266980799187), powerIntervalFromScaled (176550169303/102789888000:ℚ) (32694135836017,32871463500380)⟩,⟨powerIntervalFromScaled (1138199253898878687/1000000000000000000:ℚ) (12071801004206,12075044825997), powerIntervalFromScaled (1251352802350265943/1000000000000000000:ℚ) (13856173176895,13862623210909)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30354656778126,30508950534629), powerIntervalFromScaled (114271108129/68526592000:ℚ) (30644271273659,30801372662826)⟩,⟨powerIntervalFromScaled (946500470908970353/1000000000000000000:ℚ) (9230327400807,9231380841109), powerIntervalFromScaled (504770836339915417/500000000000000000:ℚ) (10139088416334,10139288263115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30806518246015,30965198041638)⟩,⟨powerIntervalFromScaled (964438117013370353/1000000000000000000:ℚ) (9486231346818,9486944309959), powerIntervalFromScaled (512962105280515417/500000000000000000:ℚ) (10379290759358,10379842136131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176550169303/102789888000:ℚ) (32694135836017,32871463500380), powerIntervalFromScaled (354583552291/205579776000:ℚ) (32995647379272,33176001017934)⟩,⟨powerIntervalFromScaled (1180448376698070353/1000000000000000000:ℚ) (12729039534087,12733423177274), powerIntervalFromScaled (623502254095315417/500000000000000000:ℚ) (13786194389688,13792512199649)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (114271108129/68526592000:ℚ) (30644271273659,30801372662826), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809)⟩,⟨powerIntervalFromScaled (957682725006958111/1000000000000000000:ℚ) (9389599449726,9390442149342), powerIntervalFromScaled (510633534736788249/500000000000000000:ℚ) (10310828625662,10311278992322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30806518246015,30965198041638), powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420)⟩,⟨powerIntervalFromScaled (973907422242558111/1000000000000000000:ℚ) (9622204997894,9622733035955), powerIntervalFromScaled (517951264867338249/500000000000000000:ℚ) (10526452307135,10527222987369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354583552291/205579776000:ℚ) (32995647379272,33176001017934), powerIntervalFromScaled (14836115249/8565824000:ℚ) (33298663511612,33482071027205)⟩,⟨powerIntervalFromScaled (1192820335568258111/1000000000000000000:ℚ) (12923551218477,12928281613759), powerIntervalFromScaled (629971237556588249/500000000000000000:ℚ) (13994735006264,14001448339397)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809), powerIntervalFromScaled (345779751757/205579776000:ℚ) (31227986400004,31390784773478)⟩,⟨powerIntervalFromScaled (968837287762093717/1000000000000000000:ℚ) (9549325396562,9549952893856), powerIntervalFromScaled (258241434591644103/250000000000000000:ℚ) (10483072914533,10483778642363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591)⟩,⟨powerIntervalFromScaled (983331134272593717/1000000000000000000:ℚ) (9758124635253,9758465089052), powerIntervalFromScaled (261458968344469103/250000000000000000:ℚ) (10673591948677,10674584839278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14836115249/8565824000:ℚ) (33298663511612,33482071027205), powerIntervalFromScaled (357549979661/205579776000:ℚ) (33603185426815,33789674808130)⟩,⟨powerIntervalFromScaled (1205165565054793717/1000000000000000000:ℚ) (13118558904996,13123641137696), powerIntervalFromScaled (318213685457944103/250000000000000000:ℚ) (14203834142946,14210948519254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (31227986400004,31390784773478), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208)⟩,⟨powerIntervalFromScaled (48998200112300491/50000000000000000:ℚ) (9709491371399,9709899256001), powerIntervalFromScaled (1044637510429550117/1000000000000000000:ℚ) (10655807123735,10656773000873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591), powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882)⟩,⟨powerIntervalFromScaled (49635453727845491/50000000000000000:ℚ) (9893975864570,9894126136565), powerIntervalFromScaled (1055724049496950117/1000000000000000000:ℚ) (10820694828866,10821912772099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357549979661/205579776000:ℚ) (33603185426815,33789674808130), powerIntervalFromScaled (179516596673/102789888000:ℚ) (33909214314636,34098813636390)⟩,⟨powerIntervalFromScaled (60874195246355491/50000000000000000:ℚ) (13314048990535,13319488090413), powerIntervalFromScaled (1285741135947750117/1000000000000000000:ℚ) (14413477812060,14420998694144)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31817691197383,31986296099887)⟩,⟨powerIntervalFromScaled (24776567824200639/25000000000000000:ℚ) (9870083665472,9870267578193), powerIntervalFromScaled (1056282218277934767/1000000000000000000:ℚ) (10829017251197,10830248012688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557)⟩,⟨powerIntervalFromScaled (25051026652103139/25000000000000000:ℚ) (10029702000581,10029744446546), powerIntervalFromScaled (1065566867744934767/1000000000000000000:ℚ) (10967746245189,10969192018906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179516596673/102789888000:ℚ) (33909214314636,34098813636390), powerIntervalFromScaled (120172135677/68526592000:ℚ) (34216751360840,34409488783437)⟩,⟨powerIntervalFromScaled (30744379910435639/25000000000000000:ℚ) (13510008007602,13515808948951), powerIntervalFromScaled (1298601486632934767/1000000000000000000:ℚ) (14623652159422,14631584952549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31817691197383,31986296099887), powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948)⟩,⟨powerIntervalFromScaled (250533316462933271/250000000000000000:ℚ) (10031044359692,10031088726941), powerIntervalFromScaled (533949848022713441/500000000000000000:ℚ) (11002689447948,11004189775814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442)⟩,⟨powerIntervalFromScaled (252831733338633271/250000000000000000:ℚ) (10165178654886,10165416293804), powerIntervalFromScaled (537682069697413441/500000000000000000:ℚ) (11114731644742,11116407962611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120172135677/68526592000:ℚ) (34216751360840,34409488783437), powerIntervalFromScaled (90499905179/51394944000:ℚ) (34525797747230,34721701516529)⟩,⟨powerIntervalFromScaled (310509820549358271/250000000000000000:ℚ) (13706422621262,13712590322998), powerIntervalFromScaled (655717812301763441/500000000000000000:ℚ) (14834343461357,14842693513539)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32413395395312,32587917071403)⟩,⟨powerIntervalFromScaled (506587754105365417/500000000000000000:ℚ) (10192216252541,10192493156823), powerIntervalFromScaled (1079489779358175177/1000000000000000000:ℚ) (11176810014250,11178584537561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951)⟩,⟨powerIntervalFromScaled (510283251176965417/500000000000000000:ℚ) (10300542221931,10300977467897), powerIntervalFromScaled (1085115677312975177/1000000000000000000:ℚ) (11261636621346,11263546133083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90499905179/51394944000:ℚ) (34525797747230,34721701516529), powerIntervalFromScaled (363482834401/205579776000:ℚ) (34836354651679,35035453098760)⟩,⟨powerIntervalFromScaled (627138003176565417/500000000000000000:ℚ) (13903279626150,13909818951910), powerIntervalFromScaled (1324243382093875177/1000000000000000000:ℚ) (15045538121831,15054310723905)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32413395395312,32587917071403), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876)⟩,⟨powerIntervalFromScaled (512094644362975261/500000000000000000:ℚ) (10353770057671,10354283705126), powerIntervalFromScaled (1091052305310226619/1000000000000000000:ℚ) (11351365395894,11353418690841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107)⟩,⟨powerIntervalFromScaled (514879800265425261/500000000000000000:ℚ) (10435778969976,10436414176436), powerIntervalFromScaled (1094821295933326619/1000000000000000000:ℚ) (11408446912762,11410592204367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363482834401/205579776000:ℚ) (34836354651679,35035453098760), powerIntervalFromScaled (60827674681/34263296000:ℚ) (35148423248155,35350744789089)⟩,⟨powerIntervalFromScaled (633242607181325261/500000000000000000:ℚ) (14100565943632,14107481701872), powerIntervalFromScaled (1337024592831526619/1000000000000000000:ℚ) (15257222669693,15266423055395)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876), powerIntervalFromScaled (354679033867/205579776000:ℚ) (33015108656498,33195658046640)⟩,⟨powerIntervalFromScaled (16174600897232331/15625000000000000:ℚ) (10515692721178,10516447267109), powerIntervalFromScaled (220517422487851943/200000000000000000:ℚ) (11526342180646,11528678770618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107), powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567)⟩,⟨powerIntervalFromScaled (32465814274136537/31250000000000000:ℚ) (10570875310306,10571712770309), powerIntervalFromScaled (220896162246391943/200000000000000000:ℚ) (11555148398018,11557531992011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60827674681/34263296000:ℚ) (35148423248155,35350744789089), powerIntervalFromScaled (366449261771/205579776000:ℚ) (35462004706752,35667577842375)⟩,⟨powerIntervalFromScaled (39958336033511537/31250000000000000:ℚ) (14298268619035,14305565563128), powerIntervalFromScaled (269955818402551943/200000000000000000:ℚ) (15469383756007,15479017102060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (33015108656498,33195658046640), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (523065432824787231/500000000000000000:ℚ) (10677971330741,10678970879708), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (524002850690837231/500000000000000000:ℚ) (10705817794569,10706859741019), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366449261771/205579776000:ℚ) (35462004706752,35667577842375), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35777100193722,35985953509400)⟩,⟨powerIntervalFromScaled (645410235337487231/500000000000000000:ℚ) (14496374818996,14504057647336), powerIntervalFromScaled (1362506716278383797/1000000000000000000:ℚ) (15682008151485,15692079577679)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T12Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T12Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (3518156803/12848736000:ℚ) (578629444021,586173230968)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689), powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523)⟩,⟨powerIntervalFromScaled (94790572702215771/250000000000000000:ℚ) (2435049814662,2439956140005), powerIntervalFromScaled (323491679194447427/500000000000000000:ℚ) (5303260150118,5308055225543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273), powerIntervalFromScaled (2782517559/8565824000:ℚ) (842696687899,852225646104)⟩,⟨powerIntervalFromScaled (110470811137690771/250000000000000000:ℚ) (3043319187310,3048482358252), powerIntervalFromScaled (346085649627347427/500000000000000000:ℚ) (5851291780232,5855761767929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/12848736000:ℚ) (578629444021,586173230968), powerIntervalFromScaled (1963766233/5139494400:ℚ) (1204405305383,1216048694959)⟩,⟨powerIntervalFromScaled (101375234916315771/250000000000000000:ℚ) (2685299410486,2690334921721), powerIntervalFromScaled (334422117046047427/500000000000000000:ℚ) (5566275629441,5570924266821)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1885539300355,1899892653609)⟩,⟨powerIntervalFromScaled (267414421724379513/500000000000000000:ℚ) (4018944411956,4024167997909), powerIntervalFromScaled (165752054789510317/250000000000000000:ℚ) (5495670659060,5500360380340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (842696687899,852225646104), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1182916866494,1194450258072)⟩,⟨powerIntervalFromScaled (302686541501229513/500000000000000000:ℚ) (4813824787329,4818842154237), powerIntervalFromScaled (181349194017535317/250000000000000000:ℚ) (6264862175430,6269038015258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/5139494400:ℚ) (1204405305383,1216048694959), powerIntervalFromScaled (22420179889/51394944000:ℚ) (1612059734512,1625488657940)⟩,⟨powerIntervalFromScaled (281134621507829513/500000000000000000:ℚ) (4322785193621,4327954220455), powerIntervalFromScaled (172306478580435317/250000000000000000:ℚ) (5815058776612,5819552592806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1885539300355,1899892653609), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (570028823769394803/1000000000000000000:ℚ) (4409955180785,4415102840866), powerIntervalFromScaled (693708278783796209/1000000000000000000:ℚ) (5870227108923,5874684516637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1182916866494,1194450258072), powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877)⟩,⟨powerIntervalFromScaled (647812789765294803/1000000000000000000:ℚ) (5313166277709,5317956168762), powerIntervalFromScaled (763970522169896209/1000000000000000000:ℚ) (6755957704375,6759733935703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22420179889/51394944000:ℚ) (1612059734512,1625488657940), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728)⟩,⟨powerIntervalFromScaled (597814925480194803/1000000000000000000:ℚ) (4726530235309,4731579998626), powerIntervalFromScaled (721056235368096209/1000000000000000000:ℚ) (6210332621540,6214549527205)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777)⟩,⟨powerIntervalFromScaled (154161811613591113/250000000000000000:ℚ) (4944964608771,4949929082125), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877), powerIntervalFromScaled (927505853/2015488000:ℚ) (1813260381927,1827388166695)⟩,⟨powerIntervalFromScaled (174454076715641113/250000000000000000:ℚ) (5920931333757,5925354627828), powerIntervalFromScaled (15121263053517247/20000000000000000:ℚ) (6654342313692,6658205527256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2085252176127,2100164517728), powerIntervalFromScaled (10637582491/20557977600:ℚ) (2346916375715,2362430221701)⟩,⟨powerIntervalFromScaled (161078025340491113/250000000000000000:ℚ) (5271396011557,5276207584118), powerIntervalFromScaled (14124463314939247/20000000000000000:ℚ) (6025119778414,6029471040067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982)⟩,⟨powerIntervalFromScaled (621631858354818721/1000000000000000000:ℚ) (5003296210946,5008235557349), powerIntervalFromScaled (170607191680812687/250000000000000000:ℚ) (5731712718854,5736260123654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1813260381927,1827388166695), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330)⟩,⟨powerIntervalFromScaled (706021980520018721/1000000000000000000:ℚ) (6022619789215,6026972809496), powerIntervalFromScaled (190852538227387687/250000000000000000:ℚ) (6748740675426,6752523156663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10637582491/20557977600:ℚ) (2346916375715,2362430221701), powerIntervalFromScaled (27985215007/51394944000:ℚ) (2625537052234,2641545337747)⟩,⟨powerIntervalFromScaled (648974293578318721/1000000000000000000:ℚ) (5327048173596,5331830755312), powerIntervalFromScaled (177511138382687687/250000000000000000:ℚ) (6072667211275,6076984744998)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3042019619884,3058519645110)⟩,⟨powerIntervalFromScaled (127473103576638619/200000000000000000:ℚ) (5188816036955,5193669083142), powerIntervalFromScaled (668943061913420011/1000000000000000000:ℚ) (5567473693832,5572121623028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330), powerIntervalFromScaled (34317716561/68526592000:ℚ) (2183988504797,2199144444482)⟩,⟨powerIntervalFromScaled (144660607589198619/200000000000000000:ℚ) (6238540205210,6242735952673), powerIntervalFromScaled (753180664293820011/1000000000000000000:ℚ) (6617420523639,6621314796635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27985215007/51394944000:ℚ) (2625537052234,2641545337747), powerIntervalFromScaled (114723377587/205579776000:ℚ) (2771260677686,2787472965905)⟩,⟨powerIntervalFromScaled (132894037160738619/200000000000000000:ℚ) (5513331212793,5518010778181), powerIntervalFromScaled (696250132255020011/1000000000000000000:ℚ) (5901584363279,5906020747171)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3042019619884,3058519645110), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454)⟩,⟨powerIntervalFromScaled (159189319082334051/250000000000000000:ℚ) (5181604834063,5186461413454), powerIntervalFromScaled (668057928844896449/1000000000000000000:ℚ) (5556746332620,5561400589756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34317716561/68526592000:ℚ) (2183988504797,2199144444482), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792)⟩,⟨powerIntervalFromScaled (181049821298884051/250000000000000000:ℚ) (6249803356309,6253990604627), powerIntervalFromScaled (753861040353596449/1000000000000000000:ℚ) (6626129652359,6630016625413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114723377587/205579776000:ℚ) (2771260677686,2787472965905), powerIntervalFromScaled (58752947573/102789888000:ℚ) (2921288081301,2937673963518)⟩,⟨powerIntervalFromScaled (165893141905734051/250000000000000000:ℚ) (5502485882215,5507171693889), powerIntervalFromScaled (695133823064696449/1000000000000000000:ℚ) (5887806706966,5892252357537)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791)⟩,⟨powerIntervalFromScaled (635162797439140109/1000000000000000000:ℚ) (5162715909008,5167581675418), powerIntervalFromScaled (666187240950177007/1000000000000000000:ℚ) (5534095901470,5538763422873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2452159360882,2467876766323)⟩,⟨powerIntervalFromScaled (724065795785940109/1000000000000000000:ℚ) (6248125389509,6252313905849), powerIntervalFromScaled (753513263733677007/1000000000000000000:ℚ) (6621677501911,6625568208770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58752947573/102789888000:ℚ) (2921288081301,2937673963518), powerIntervalFromScaled (24057682541/41115955200:ℚ) (3075639941916,3092167834359)⟩,⟨powerIntervalFromScaled (661636688982340109/1000000000000000000:ℚ) (5479118735128,5483817901404), powerIntervalFromScaled (692980142873577007/1000000000000000000:ℚ) (5861254206656,5865717586518)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617)⟩,⟨powerIntervalFromScaled (158146230704804523/250000000000000000:ℚ) (5132223016432,5137103405833), powerIntervalFromScaled (82916764011277571/125000000000000000:ℚ) (5499605906338,5504293371600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2452159360882,2467876766323), powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427)⟩,⟨powerIntervalFromScaled (180726209934554523/250000000000000000:ℚ) (6233538086865,6237737599633), powerIntervalFromScaled (94017478198315071/125000000000000000:ℚ) (6604104256611,6608009659668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24057682541/41115955200:ℚ) (3075639941916,3092167834359), powerIntervalFromScaled (15383866283/25697472000:ℚ) (3234336550205,3250973711561)⟩,⟨powerIntervalFromScaled (164666247131204523/250000000000000000:ℚ) (5443309355621,5448028711783), powerIntervalFromScaled (86223970935390071/125000000000000000:ℚ) (5822014210243,5826503477094)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944)⟩,⟨powerIntervalFromScaled (629026657150178621/1000000000000000000:ℚ) (5090226530125,5095126636387), powerIntervalFromScaled (20609432437264839/31250000000000000:ℚ) (5453386054495,5458099763082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362)⟩,⟨powerIntervalFromScaled (720718867708378621/1000000000000000000:ℚ) (6206100585644,6210320649996), powerIntervalFromScaled (11714740912424607/15625000000000000:ℚ) (6573477126467,6577407983230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/25697472000:ℚ) (3234336550205,3250973711561), powerIntervalFromScaled (125853447823/205579776000:ℚ) (3397397824697,3414110372997)⟩,⟨powerIntervalFromScaled (654660078244878621/1000000000000000000:ℚ) (5395166281123,5399912251984), powerIntervalFromScaled (21424111434321089/31250000000000000:ℚ) (5770202576386,5774725446512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539)⟩,⟨powerIntervalFromScaled (624491177416784417/1000000000000000000:ℚ) (5036853556458,5041778008053), powerIntervalFromScaled (654693907019762577/1000000000000000000:ℚ) (5395572375464,5400318124378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481)⟩,⟨powerIntervalFromScaled (717510519222584417/1000000000000000000:ℚ) (6165899382897,6170149247123), powerIntervalFromScaled (746326945617362577/1000000000000000000:ℚ) (6529890366453,6533857096922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125853447823/205579776000:ℚ) (3397397824697,3414110372997), powerIntervalFromScaled (64317982691/102789888000:ℚ) (3564843326794,3581596255691)⟩,⟨powerIntervalFromScaled (649624752201584417/1000000000000000000:ℚ) (5334827190676,5339605653917), powerIntervalFromScaled (680322610515562577/1000000000000000000:ℚ) (5705963862693,5710527475323)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539), powerIntervalFromScaled (33820147243/51394944000:ℚ) (3982549781167,3999251000656)⟩,⟨powerIntervalFromScaled (61898184340231873/100000000000000000:ℚ) (4972258147407,4977210985083), powerIntervalFromScaled (162228503115402863/250000000000000000:ℚ) (5326327435004,5331110397486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3039745033088,3056243112114)⟩,⟨powerIntervalFromScaled (71328263225651873/100000000000000000:ℚ) (6113048430372,6117336903103), powerIntervalFromScaled (185473383235752863/250000000000000000:ℚ) (6473465381297,6477477936252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64317982691/102789888000:ℚ) (3564843326794,3581596255691), powerIntervalFromScaled (131418482941/205579776000:ℚ) (3736692274859,3753449469344)⟩,⟨powerIntervalFromScaled (64356199653351873/100000000000000000:ℚ) (5262459203911,5267275354173), powerIntervalFromScaled (168512047218952863/250000000000000000:ℚ) (5629471617149,5634082399648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (3982549781167,3999251000656), powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285)⟩,⟨powerIntervalFromScaled (306251104822856591/500000000000000000:ℚ) (4896621617251,4901606172659), powerIntervalFromScaled (64216606659993903/100000000000000000:ℚ) (5245840646168,5250665251458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3039745033088,3056243112114), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265)⟩,⟨powerIntervalFromScaled (354019127173856591/500000000000000000:ℚ) (6047689321612,6052024639841), powerIntervalFromScaled (73644654140783903/100000000000000000:ℚ) (6404350918000,6408418648166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131418482941/205579776000:ℚ) (3736692274859,3753449469344), powerIntervalFromScaled (15788353/24185856:ℚ) (3912963557467,3929687809039)⟩,⟨powerIntervalFromScaled (318237500485156591/500000000000000000:ℚ) (5178259296206,5183117509925), powerIntervalFromScaled (66675181723073903/100000000000000000:ℚ) (5540928778046,5545592311945)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146)⟩,⟨powerIntervalFromScaled (146816566147894511/250000000000000000:ℚ) (4605537083194,4610627942267), powerIntervalFromScaled (160799177154290939/250000000000000000:ℚ) (5258108856539,5262927227360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224)⟩,⟨powerIntervalFromScaled (171283072195944511/250000000000000000:ℚ) (5764817896810,5769344221356), powerIntervalFromScaled (184683018605865939/250000000000000000:ℚ) (6433322712762,6437367442888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/24185856:ℚ) (3912963557467,3929687809039), powerIntervalFromScaled (69883017809/102789888000:ℚ) (4278847105746,4295389544876)⟩,⟨powerIntervalFromScaled (152465273579644511/250000000000000000:ℚ) (4865896417065,4870893383050), powerIntervalFromScaled (166794936996565939/250000000000000000:ℚ) (5546109640411,5550770142883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (35544487205049301/62500000000000000:ℚ) (4395121468578,4400272939296), powerIntervalFromScaled (623777706951315623/1000000000000000000:ℚ) (5028473590292,5033401791343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227)⟩,⟨powerIntervalFromScaled (41794830462443051/62500000000000000:ℚ) (5564736805764,5569386352216), powerIntervalFromScaled (721682594248815623/1000000000000000000:ℚ) (6218192243222,6222403271768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/102789888000:ℚ) (4278847105746,4295389544876), powerIntervalFromScaled (9083191921/12848736000:ℚ) (4662638940671,4678837969119)⟩,⟨powerIntervalFromScaled (36856795525618051/62500000000000000:ℚ) (4633464567537,4638546338598), powerIntervalFromScaled (646390963960315623/1000000000000000000:ℚ) (5296188568748,5300987328967)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6503499601412,6516230664247)⟩,⟨powerIntervalFromScaled (210953485956523787/500000000000000000:ℚ) (2845003310288,2850103671058), powerIntervalFromScaled (78597404209595371/125000000000000000:ℚ) (5087310335393,5092211792498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5435258634567,5450342059269)⟩,⟨powerIntervalFromScaled (264247916205423787/500000000000000000:ℚ) (3949812946428,3955044461344), powerIntervalFromScaled (91107914069832871/125000000000000000:ℚ) (6308518926802,6312661401640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/12848736000:ℚ) (4662638940671,4678837969119), powerIntervalFromScaled (20948901401/25697472000:ℚ) (6379635595960,6392682924491)⟩,⟨powerIntervalFromScaled (217130872944323787/500000000000000000:ℚ) (2967162515699,2972303813032), powerIntervalFromScaled (81225142269070371/125000000000000000:ℚ) (5336937252942,5341714596258)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6503499601412,6516230664247), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (238670019929512769/500000000000000000:ℚ) (3405445404449,3410676516481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5435258634567,5450342059269), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (192823586526867907/500000000000000000:ℚ) (2495950015090,2500891018016), powerIntervalFromScaled (292082068271762769/500000000000000000:ℚ) (4570143304040,4575245333989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/25697472000:ℚ) (6379635595960,6392682924491), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (244863220202112769/500000000000000000:ℚ) (3534921972013,3540163733834)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (927505853/856582400:ℚ) (11903071750475,11912544242905)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226362053933276213/500000000000000000:ℚ) (3152680961526,3157870808774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13324931907381,13342408862157)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (685381799450215623/1000000000000000000:ℚ) (5767876216973,5772400580401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11903071750475,11912544242905), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (598007588242115623/1000000000000000000:ℚ) (4728749208160,4733798176248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13324931907381,13342408862157), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (775045764659815623/1000000000000000000:ℚ) (6899091256162,6902741282184)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880)⟩,⟨powerIntervalFromScaled (413650482429994803/1000000000000000000:ℚ) (2764269327900,2769338549505), powerIntervalFromScaled (653290506407296209/1000000000000000000:ℚ) (5378733434579,5383488350148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072), powerIntervalFromScaled (927505853/685265920:ℚ) (19404031902042,19462855363085)⟩,⟨powerIntervalFromScaled (326910422939894803/1000000000000000000:ℚ) (1962034969176,1966593370911), powerIntervalFromScaled (573167745127796209/1000000000000000000:ℚ) (4445371993779,4450510268618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (72505495951/51394944000:ℚ) (21246953209566,21320194717587)⟩,⟨powerIntervalFromScaled (502644491246094803/1000000000000000000:ℚ) (3671557987738,3676803662671), powerIntervalFromScaled (758901680577996209/1000000000000000000:ℚ) (6690763882471,6694596171629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880), powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174)⟩,⟨powerIntervalFromScaled (244675734374929513/500000000000000000:ℚ) (3530980165074,3536221703688), powerIntervalFromScaled (186953352694360317/250000000000000000:ℚ) (6548843256387,6552794438580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19404031902042,19462855363085), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843)⟩,⟨powerIntervalFromScaled (204920649506929513/500000000000000000:ℚ) (2727268648328,2732322481328), powerIntervalFromScaled (168991634611085317/250000000000000000:ℚ) (5652824094596,5657420632541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72505495951/51394944000:ℚ) (21246953209566,21320194717587), powerIntervalFromScaled (7528801351/5139494400:ℚ) (23073523314959,23161782045041)⟩,⟨powerIntervalFromScaled (297066714883129513/500000000000000000:ℚ) (4684191797907,4689256449282), powerIntervalFromScaled (217616162341035317/250000000000000000:ℚ) (8170342132333,8172695016280)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058)⟩,⟨powerIntervalFromScaled (304858026288061281/500000000000000000:ℚ) (4864210842674,4869208481519), powerIntervalFromScaled (375564242549997427/500000000000000000:ℚ) (6591173440960,6595089615326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843), powerIntervalFromScaled (49157810209/34263296000:ℚ) (22045087396681,22124805363543)⟩,⟨powerIntervalFromScaled (269222650409461281/500000000000000000:ℚ) (4058590124804,4063808397326), powerIntervalFromScaled (341903857424247427/500000000000000000:ℚ) (5748590751481,5753127442846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7528801351/5139494400:ℚ) (23073523314959,23161782045041), powerIntervalFromScaled (153358544579/102789888000:ℚ) (24017572598423,24113857380408)⟩,⟨powerIntervalFromScaled (365679724029761281/500000000000000000:ℚ) (6340013467161,6344131604799), powerIntervalFromScaled (441356458267497427/500000000000000000:ℚ) (8338338446404,8340497820052)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887)⟩,⟨powerIntervalFromScaled (647204418802182697/1000000000000000000:ℚ) (5305899769102,5310693465656), powerIntervalFromScaled (79378562822748327/100000000000000000:ℚ) (7143410707662,7146835589115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (22045087396681,22124805363543), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435)⟩,⟨powerIntervalFromScaled (580435684496482697/1000000000000000000:ℚ) (4527716921168,4532831826789), powerIntervalFromScaled (73125179598228327/100000000000000000:ℚ) (6338654172249,6342773364881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153358544579/102789888000:ℚ) (24017572598423,24113857380408), powerIntervalFromScaled (78070531069/51394944000:ℚ) (24982227147885,25086889689993)⟩,⟨powerIntervalFromScaled (777684204670682697/1000000000000000000:ℚ) (6933328243292,6936947451615), powerIntervalFromScaled (93458042633808327/100000000000000000:ℚ) (9061490518752,9062763083469)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742)⟩,⟨powerIntervalFromScaled (3419042698801019/5000000000000000:ℚ) (5748600852880,5753137537812), powerIntervalFromScaled (835595217053369573/1000000000000000000:ℚ) (7697995549001,7700865831744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23907929167569,24003272888970)⟩,⟨powerIntervalFromScaled (3108993127455519/5000000000000000:ℚ) (5005251480281,5010189967589), powerIntervalFromScaled (778110668376169573/1000000000000000000:ℚ) (6938867117377,6942481317349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78070531069/51394944000:ℚ) (24982227147885,25086889689993), powerIntervalFromScaled (158923579697/102789888000:ℚ) (25967557483362,26080954479193)⟩,⟨powerIntervalFromScaled (4116983910589019/5000000000000000:ℚ) (7534848728834,7537888257858), powerIntervalFromScaled (985878827398469573/1000000000000000000:ℚ) (9794972892630,9795262025980)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639)⟩,⟨powerIntervalFromScaled (93321755468958523/125000000000000000:ℚ) (6533039750532,6537003902779), powerIntervalFromScaled (830434868588165429/1000000000000000000:ℚ) (7628845284236,7631787909579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23907929167569,24003272888970), powerIntervalFromScaled (102953149683/68526592000:ℚ) (24386490429335,24485958469727)⟩,⟨powerIntervalFromScaled (86197645421083523/125000000000000000:ℚ) (5819425172402,5823916134049), powerIntervalFromScaled (775573804996965429/1000000000000000000:ℚ) (6905938972320,6909582853828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158923579697/102789888000:ℚ) (25967557483362,26080954479193), powerIntervalFromScaled (320629676953/205579776000:ℚ) (26467997831094,26585897355860)⟩,⟨powerIntervalFromScaled (111942999368496023/125000000000000000:ℚ) (8515473664075,8517423784640), powerIntervalFromScaled (985567693610265429/1000000000000000000:ℚ) (9790470512609,9790765927247)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199)⟩,⟨powerIntervalFromScaled (191190487983465771/250000000000000000:ℚ) (6766154693454,6769922075535), powerIntervalFromScaled (850116681454626843/1000000000000000000:ℚ) (7893633485346,7896294335049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102953149683/68526592000:ℚ) (24386490429335,24485958469727), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049)⟩,⟨powerIntervalFromScaled (177593713023665771/250000000000000000:ℚ) (6076782433130,6081097022722), powerIntervalFromScaled (797945242239626843/1000000000000000000:ℚ) (7198001673307,7201374607635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320629676953/205579776000:ℚ) (26467997831094,26585897355860), powerIntervalFromScaled (1189015421/755808000:ℚ) (26973633114082,27096126184424)⟩,⟨powerIntervalFromScaled (229631398067640771/250000000000000000:ℚ) (8835638846083,8837197516733), powerIntervalFromScaled (1010168799677126843/1000000000000000000:ℚ) (10148251016963,10148464125003)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368)⟩,⟨powerIntervalFromScaled (782721276053343383/1000000000000000000:ℚ) (6998837723556,7002397295060), powerIntervalFromScaled (108696808397521549/125000000000000000:ℚ) (8158174302147,8160541012142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25359096200285,25467078729416)⟩,⟨powerIntervalFromScaled (731005026940743383/1000000000000000000:ℚ) (6335538628237,6339660237380), powerIntervalFromScaled (102519871535621549/125000000000000000:ℚ) (7491729307351,7494812732172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1189015421/755808000:ℚ) (26973633114082,27096126184424), powerIntervalFromScaled (326194712071/205579776000:ℚ) (27484471868264,27611650107901)⟩,⟨powerIntervalFromScaled (941347354235643383/1000000000000000000:ℚ) (9157218187216,9158367056336), powerIntervalFromScaled (129327013766684049/125000000000000000:ℚ) (10507443692703,10508185879637)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946)⟩,⟨powerIntervalFromScaled (100056257536962153/125000000000000000:ℚ) (7230937803587,7234279111528), powerIntervalFromScaled (888806098627514823/1000000000000000000:ℚ) (8422310313710,8424371150607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25359096200285,25467078729416), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261)⟩,⟨powerIntervalFromScaled (93933737610387153/125000000000000000:ℚ) (6595537832780,6599450375663), powerIntervalFromScaled (842213046959014823/1000000000000000000:ℚ) (7786962219637,7789738129087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326194712071/205579776000:ℚ) (27484471868264,27611650107901), powerIntervalFromScaled (32897722963/20557977600:ℚ) (28000522570295,28132478206585)⟩,⟨powerIntervalFromScaled (120500933460124653/125000000000000000:ℚ) (9480061911563,9480783199701), powerIntervalFromScaled (1058907649591414823/1000000000000000000:ℚ) (10868189832082,10869481050129)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325)⟩,⟨powerIntervalFromScaled (102243298479469023/125000000000000000:ℚ) (7462307946645,7465421119931), powerIntervalFromScaled (907809491388504101/1000000000000000000:ℚ) (8685888009375,8687631865317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26352404633959,26469260249036)⟩,⟨powerIntervalFromScaled (96470965536031523/125000000000000000:ℚ) (6856628760666,6860316672244), powerIntervalFromScaled (864105559159604101/1000000000000000000:ℚ) (8083545129025,8085996072065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32897722963/20557977600:ℚ) (28000522570295,28132478206585), powerIntervalFromScaled (331759747189/205579776000:ℚ) (28521793638459,28658619499017)⟩,⟨powerIntervalFromScaled (123313019655794023/125000000000000000:ℚ) (9804023928910,9804300426216), powerIntervalFromScaled (1083041484157704101/1000000000000000000:ℚ) (11230338866196,11232198465721)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325), powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043)⟩,⟨powerIntervalFromScaled (850192229060936613/1000000000000000000:ℚ) (7894655305601,7897315043164), powerIntervalFromScaled (902552254401531581/1000000000000000000:ℚ) (8612715418628,8614548429011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26352404633959,26469260249036), powerIntervalFromScaled (214253852043/137053184000:ℚ) (26603974655929,26723105149378)⟩,⟨powerIntervalFromScaled (806880633168136613/1000000000000000000:ℚ) (7315709584425,7318968511766), powerIntervalFromScaled (860317940435031581/1000000000000000000:ℚ) (8031985152893,8034493718796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331759747189/205579776000:ℚ) (28521793638459,28658619499017), powerIntervalFromScaled (666302011937/411159552000:ℚ) (28784389424814,28923685394527)⟩,⟨powerIntervalFromScaled (1023819533618136613/1000000000000000000:ℚ) (10348333498392,10348839120149), powerIntervalFromScaled (1080375964949931581/1000000000000000000:ℚ) (11190158509922,11191954214474)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210)⟩,⟨powerIntervalFromScaled (858907206948741411/1000000000000000000:ℚ) (8012807617570,8015337496041), powerIntervalFromScaled (182347251558920509/200000000000000000:ℚ) (8740668950535,8742345486012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (214253852043/137053184000:ℚ) (26603974655929,26723105149378), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252)⟩,⟨powerIntervalFromScaled (817053785641041411/1000000000000000000:ℚ) (7450449041156,7453574158539), powerIntervalFromScaled (174197659379760509/200000000000000000:ℚ) (8177502484348,8179847220083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (666302011937/411159552000:ℚ) (28784389424814,28923685394527), powerIntervalFromScaled (83635566187/51394944000:ℚ) (29048293433562,29190082942916)⟩,⟨powerIntervalFromScaled (1035095262529541411/1000000000000000000:ℚ) (10514522571913,10515275364121), powerIntervalFromScaled (218433875093040509/200000000000000000:ℚ) (11368274138191,11370354641806)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423)⟩,⟨powerIntervalFromScaled (216890806539292983/250000000000000000:ℚ) (8130703749460,8133101578615), powerIntervalFromScaled (460430924987320529/500000000000000000:ℚ) (8868392972210,8869910654804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252), powerIntervalFromScaled (216108863749/137053184000:ℚ) (27111013703491,27234762415364)⟩,⟨powerIntervalFromScaled (206796108449067983/250000000000000000:ℚ) (7585388988302,7588376620096), powerIntervalFromScaled (440808499334370529/500000000000000000:ℚ) (8323263302574,8325440239062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83635566187/51394944000:ℚ) (29048293433562,29190082942916), powerIntervalFromScaled (134373409411/82231910400:ℚ) (29313506700965,29457813254549)⟩,⟨powerIntervalFromScaled (261582344534067983/250000000000000000:ℚ) (10680918713850,10681922745434), powerIntervalFromScaled (551961041293620529/500000000000000000:ℚ) (11546646896278,11549016607412)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323)⟩,⟨powerIntervalFromScaled (876160059283274201/1000000000000000000:ℚ) (8248326610423,8250590271544), powerIntervalFromScaled (185985757336212233/200000000000000000:ℚ) (8995869744395,8997226271264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (216108863749/137053184000:ℚ) (27111013703491,27234762415364), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27366484859029,27492577062489)⟩,⟨powerIntervalFromScaled (837272370506374201/1000000000000000000:ℚ) (7720512001969,7723358537570), powerIntervalFromScaled (178440764619532233/200000000000000000:ℚ) (8469249716227,8471254952142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134373409411/82231910400:ℚ) (29313506700965,29457813254549), powerIntervalFromScaled (337324782307/205579776000:ℚ) (29580030259801,29726877436098)⟩,⟨powerIntervalFromScaled (1057521670253774201/1000000000000000000:ℚ) (10847504907454,10848764176468), powerIntervalFromScaled (223126772091712233/200000000000000000:ℚ) (11725259247850,11727922501401)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615)⟩,⟨powerIntervalFromScaled (176939496211259523/200000000000000000:ℚ) (8365659321400,8367786766884), powerIntervalFromScaled (234734206484647793/250000000000000000:ℚ) (9123081736808,9124274879876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27366484859029,27492577062489), powerIntervalFromScaled (43592775091/27410636800:ℚ) (27623258516202,27751717233498)⟩,⟨powerIntervalFromScaled (169463478136759523/200000000000000000:ℚ) (7855800885709,7858502779365), powerIntervalFromScaled (225687137431722793/250000000000000000:ℚ) (8615444056051,8617273757662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337324782307/205579776000:ℚ) (29580030259801,29726877436098), powerIntervalFromScaled (677432082173/411159552000:ℚ) (29847865139388,29997276590576)⟩,⟨powerIntervalFromScaled (213734386152199523/200000000000000000:ℚ) (11014264324596,11015782758426), powerIntervalFromScaled (281826121358672793/250000000000000000:ℚ) (11904093842411,11907054899892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090)⟩,⟨powerIntervalFromScaled (893175268298795951/1000000000000000000:ℚ) (8482685210852,8484674463817), powerIntervalFromScaled (118485716001936717/125000000000000000:ℚ) (9250011624025,9251039229608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43592775091/27410636800:ℚ) (27623258516202,27751717233498), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388)⟩,⟨powerIntervalFromScaled (857319291242695951/1000000000000000000:ℚ) (7991238664323,7993792434950), powerIntervalFromScaled (114156370030661717/125000000000000000:ℚ) (8761828868984,8763479269988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (677432082173/411159552000:ℚ) (29847865139388,29997276590576), powerIntervalFromScaled (170053649933/102789888000:ℚ) (30117012365611,30269011817365)⟩,⟨powerIntervalFromScaled (1079779953561295951/1000000000000000000:ℚ) (11181180321412,11182961776969), powerIntervalFromScaled (142366717005374217/125000000000000000:ℚ) (12083133511106,12086396560822)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649)⟩,⟨powerIntervalFromScaled (901593199888519909/1000000000000000000:ℚ) (8599387810664,8601236964550), powerIntervalFromScaled (239193813845750219/250000000000000000:ℚ) (9376642281540,9377502269968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388), powerIntervalFromScaled (219818887161/137053184000:ℚ) (28140717554872,28273978667313)⟩,⟨powerIntervalFromScaled (867277871061519909/1000000000000000000:ℚ) (8126808577938,8129210808934), powerIntervalFromScaled (230927709612350219/250000000000000000:ℚ) (8908386912524,8909854313878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170053649933/102789888000:ℚ) (30117012365611,30269011817365), powerIntervalFromScaled (682997117291/411159552000:ℚ) (30387472960950,30542084212236)⟩,⟨powerIntervalFromScaled (1090845534545319909/1000000000000000000:ℚ) (11348236434120,11350284698050), powerIntervalFromScaled (287630348235425219/250000000000000000:ℚ) (12262361262669,12265930419903)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317)⟩,⟨powerIntervalFromScaled (28435970522547643/31250000000000000:ℚ) (8715750852224,8717458070392), powerIntervalFromScaled (193121034534952781/200000000000000000:ℚ) (9502956781964,9503647147193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (28140717554872,28273978667313), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611)⟩,⟨powerIntervalFromScaled (856633721628149/976562500000000:ℚ) (8262494076368,8264741415419), powerIntervalFromScaled (186825594040832781/200000000000000000:ℚ) (9055101149347,9056381919095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (682997117291/411159552000:ℚ) (30387472960950,30542084212236), powerIntervalFromScaled (13715592697/8223191040:ℚ) (30659247944499,30816494867384)⟩,⟨powerIntervalFromScaled (17216694868047259/15625000000000000:ℚ) (11515416375021,11517735163909), powerIntervalFromScaled (232413447776292781/200000000000000000:ℚ) (12441760279558,12445639586752)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269)⟩,⟨powerIntervalFromScaled (918248621676391811/1000000000000000000:ℚ) (8831758262659,8833321777981), powerIntervalFromScaled (974375246648743821/1000000000000000000:ℚ) (9628938391394,9629457200623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28663399222184,28801555718838)⟩,⟨powerIntervalFromScaled (887064273600591811/1000000000000000000:ℚ) (8398278813731,8400367972611), powerIntervalFromScaled (944502143405643821/1000000000000000000:ℚ) (9201954742175,9203045315265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13715592697/8223191040:ℚ) (30659247944499,30816494867384), powerIntervalFromScaled (688562152409/411159552000:ℚ) (30932338331998,31092244871447)⟩,⟨powerIntervalFromScaled (1112848564347791811/1000000000000000000:ℚ) (11682704028635,11685296989218), powerIntervalFromScaled (1173571058666543821/1000000000000000000:ℚ) (12621313914218,12625507341166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845)⟩,⟨powerIntervalFromScaled (926485679578790937/1000000000000000000:ℚ) (8947394161221,8948812275671), powerIntervalFromScaled (61442827884348779/62500000000000000:ℚ) (9754570565927,9754915959203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28663399222184,28801555718838), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790)⟩,⟨powerIntervalFromScaled (896891703580790937/1000000000000000000:ℚ) (8534146643282,8536074397653), powerIntervalFromScaled (59677071746505029/62500000000000000:ℚ) (9348931048860,9349827926957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (688562152409/411159552000:ℚ) (30932338331998,31092244871447), powerIntervalFromScaled (43209041873/25697472000:ℚ) (31206745135851,31369335309537)⟩,⟨powerIntervalFromScaled (1123785614562190937/1000000000000000000:ℚ) (11850083448001,11852954157383), powerIntervalFromScaled (74064539944923779/62500000000000000:ℚ) (12801005685515,12805517129551)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576)⟩,⟨powerIntervalFromScaled (116832752145966371/125000000000000000:ℚ) (9062642855821,9063913940061), powerIntervalFromScaled (991734942072061673/1000000000000000000:ℚ) (9879836948306,9880007138126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790), powerIntervalFromScaled (223528910573/137053184000:ℚ) (29191311863577,29334457329535)⟩,⟨powerIntervalFromScaled (113334378409153871/125000000000000000:ℚ) (8670081612508,8671844801710), powerIntervalFromScaled (965120775667961673/1000000000000000000:ℚ) (9496013617676,9496713368977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43209041873/25697472000:ℚ) (31206745135851,31369335309537), powerIntervalFromScaled (40831011031/24185856000:ℚ) (31482469365156,31647767263264)⟩,⟨powerIntervalFromScaled (141834928210503871/125000000000000000:ℚ) (12017538851114,12020690816983), powerIntervalFromScaled (1196451769040861673/1000000000000000000:ℚ) (12980819275274,12985652561474)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198)⟩,⟨powerIntervalFromScaled (942777423062102219/1000000000000000000:ℚ) (9177488839701,9178611332656), powerIntervalFromScaled (500162053662316451/500000000000000000:ℚ) (10004714635594,10004721364690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (29191311863577,29334457329535), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441)⟩,⟨powerIntervalFromScaled (916414052856502219/1000000000000000000:ℚ) (8806067958406,8807663485247), powerIntervalFromScaled (487682410174466451/500000000000000000:ℚ) (9643186182816,9643685441850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40831011031/24185856000:ℚ) (31482469365156,31647767263264), powerIntervalFromScaled (348454852543/205579776000:ℚ) (31759512025726,31927541810757)⟩,⟨powerIntervalFromScaled (1145529803014402219/1000000000000000000:ℚ) (12185054617509,12188491278356), powerIntervalFromScaled (603914119590266451/500000000000000000:ℚ) (13160738524958,13165897406336)⟩⟩])

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673)⟩,⟨powerIntervalFromScaled (950831687728481761/1000000000000000000:ℚ) (9291916788231,9292889196674), powerIntervalFromScaled (1008852516795749447/1000000000000000000:ℚ) (10129022529747,10129207821561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29724463768113,29872692381202)⟩,⟨powerIntervalFromScaled (926108590271281761/1000000000000000000:ℚ) (8942090102988,8943514933525), powerIntervalFromScaled (985565077648649447/1000000000000000000:ℚ) (9790432660091,9790728127524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348454852543/205579776000:ℚ) (31759512025726,31927541810757), powerIntervalFromScaled (139938444529/82231910400:ℚ) (32037874120112,32208660026699)⟩,⟨powerIntervalFromScaled (1156336553637381761/1000000000000000000:ℚ) (12352615284962,12356340010305), powerIntervalFromScaled (1219161842198349447/1000000000000000000:ℚ) (13340747432502,13346235590215)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673), powerIntervalFromScaled (339920949127/205579776000:ℚ) (30080885559767,30232536985652)⟩,⟨powerIntervalFromScaled (38695329203312829/40000000000000000:ℚ) (9528456419068,9529112250880), powerIntervalFromScaled (502296886481594107/500000000000000000:ℚ) (10066888218820,10066983983296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29724463768113,29872692381202), powerIntervalFromScaled (451695350411/274106368000:ℚ) (29858571345188,30008085529497)⟩,⟨powerIntervalFromScaled (37772683112896829/40000000000000000:ℚ) (9199328529191,9200422533054), powerIntervalFromScaled (491074313673844107/500000000000000000:ℚ) (9741036386732,9741400573053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139938444529/82231910400:ℚ) (32037874120112,32208660026699), powerIntervalFromScaled (1402166962849/822319104000:ℚ) (32177550267398,32349723345237)⟩,⟨powerIntervalFromScaled (47026324520892829/40000000000000000:ℚ) (12653975079469,12658226039462), powerIntervalFromScaled (608156204460844107/500000000000000000:ℚ) (13295418682756,13300823595157)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (30080885559767,30232536985652), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208)⟩,⟨powerIntervalFromScaled (97140063035411549/100000000000000000:ℚ) (9586149925944,9586727267125), powerIntervalFromScaled (1008775387710944681/1000000000000000000:ℚ) (10127896168280,10128079832298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (451695350411/274106368000:ℚ) (29858571345188,30008085529497), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866)⟩,⟨powerIntervalFromScaled (94916920889621549/100000000000000000:ℚ) (9268261355197,9269264955518), powerIntervalFromScaled (987176785476744681/1000000000000000000:ℚ) (9813762487791,9814025375932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1402166962849/822319104000:ℚ) (32177550267398,32349723345237), powerIntervalFromScaled (175618685051/102789888000:ℚ) (32317556647630,32491122982341)⟩,⟨powerIntervalFromScaled (118106710111721549/100000000000000000:ℚ) (12738745190588,12743146035674), powerIntervalFromScaled (1221907813024244681/1000000000000000000:ℚ) (13384475892500,13390044565288)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208), powerIntervalFromScaled (341220253001/205579776000:ℚ) (30333265232182,30487352114691)⟩,⟨powerIntervalFromScaled (975402652284496101/1000000000000000000:ℚ) (9643731014606,9644229525451), powerIntervalFromScaled (1012941663781365943/1000000000000000000:ℚ) (10188794760845,10189066690594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866), powerIntervalFromScaled (453550362117/274106368000:ℚ) (30127770917999,30279874050374)⟩,⟨powerIntervalFromScaled (954010136973996101/1000000000000000000:ℚ) (9337195560292,9338108025663), powerIntervalFromScaled (992193857349665943/1000000000000000000:ℚ) (9886497023347,9886657834546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (175618685051/102789888000:ℚ) (32317556647630,32491122982341), powerIntervalFromScaled (1407731997967/822319104000:ℚ) (32457893385219,32632859071385)⟩,⟨powerIntervalFromScaled (1186465099818596101/1000000000000000000:ℚ) (12823519187808,12828070731289), powerIntervalFromScaled (1227492359450765943/1000000000000000000:ℚ) (13473545314073,13479278616999)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (30333265232182,30487352114691), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278)⟩,⟨powerIntervalFromScaled (979389270281417269/1000000000000000000:ℚ) (9701197828123,9701617177308), powerIntervalFromScaled (31784142932124979/31250000000000000:ℚ) (10249582079080,10249942632010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453550362117/274106368000:ℚ) (30127770917999,30279874050374), powerIntervalFromScaled (45447786797/27410636800:ℚ) (30262863169320,30416269696863)⟩,⟨powerIntervalFromScaled (958839838863117269/1000000000000000000:ℚ) (9406129258689,9406949865573), powerIntervalFromScaled (3895311789791013/3906250000000000:ℚ) (9959238053014,9959296016647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1407731997967/822319104000:ℚ) (32457893385219,32632859071385), powerIntervalFromScaled (705257257763/411159552000:ℚ) (32598560604380,32774931745533)⟩,⟨powerIntervalFromScaled (1191852085585117269/1000000000000000000:ℚ) (12908295190036,12912998236631), powerIntervalFromScaled (19266656610210927/15625000000000000:ℚ) (13562625009154,13568523803113)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278), powerIntervalFromScaled (913385485/548212736:ℚ) (30586791108870,30743334255981)⟩,⟨powerIntervalFromScaled (983360458861532833/1000000000000000000:ℚ) (9758548520234,9758888384791), powerIntervalFromScaled (1021228090620395739/1000000000000000000:ℚ) (10310256216169,10310705741019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (30262863169320,30416269696863), powerIntervalFromScaled (455405373823/274106368000:ℚ) (30398283900622,30552999782950)⟩,⟨powerIntervalFromScaled (963658291475232833/1000000000000000000:ℚ) (9475060575170,9475788607889), powerIntervalFromScaled (1002194643317295739/1000000000000000000:ℚ) (10031938000445,10031983646882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (705257257763/411159552000:ℚ) (32598560604380,32774931745533), powerIntervalFromScaled (282659406617/164463820800:ℚ) (32739558429126,32917341137740)⟩,⟨powerIntervalFromScaled (1197228034981232833/1000000000000000000:ℚ) (12993071325354,12997926671210), powerIntervalFromScaled (1238628778796295739/1000000000000000000:ℚ) (13651713048537,13657778185580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (913385485/548212736:ℚ) (30586791108870,30743334255981), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638)⟩,⟨powerIntervalFromScaled (987316192649078687/1000000000000000000:ℚ) (9815781255258,9816041320548), powerIntervalFromScaled (1025348187041743657/1000000000000000000:ℚ) (10370815275809,10371354112633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (455405373823/274106368000:ℚ) (30398283900622,30552999782950), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030)⟩,⟨powerIntervalFromScaled (968465471824278687/1000000000000000000:ℚ) (9543987644955,9544622395678), powerIntervalFromScaled (1007178308180943657/1000000000000000000:ℚ) (10104581874506,10104731885392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282659406617/164463820800:ℚ) (32739558429126,32917341137740), powerIntervalFromScaled (354019887661/205579776000:ℚ) (32880886983274,33060087380748)⟩,⟨powerIntervalFromScaled (1202592924674678687/1000000000000000000:ℚ) (13077845730902,13082854163615), powerIntervalFromScaled (1244180601752743657/1000000000000000000:ℚ) (13740807512032,13747039835381)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638), powerIntervalFromScaled (343818860749/205579776000:ℚ) (30841464017820,31000484296925)⟩,⟨powerIntervalFromScaled (123907055796940213/125000000000000000:ℚ) (9872894208018,9873074167703), powerIntervalFromScaled (514726418044865417/500000000000000000:ℚ) (10431257372160,10431885852354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030), powerIntervalFromScaled (26897669737/16123904000:ℚ) (30670111312019,30827463819275)⟩,⟨powerIntervalFromScaled (121657669628277713/125000000000000000:ℚ) (9612908613602,9613449382326), powerIntervalFromScaled (506075394162365417/500000000000000000:ℚ) (10177225737627,10177480859249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354019887661/205579776000:ℚ) (32880886983274,33060087380748), powerIntervalFromScaled (1418862068203/822319104000:ℚ) (33022546390442,33203170607093)⟩,⟨powerIntervalFromScaled (150993341429577713/125000000000000000:ℚ) (13162616552816,13167778851440), powerIntervalFromScaled (624860733553265417/500000000000000000:ℚ) (13829906488406,13836306832467)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (343818860749/205579776000:ℚ) (30841464017820,31000484296925), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30969230867444,31129497556346)⟩,⟨powerIntervalFromScaled (995181194878370353/1000000000000000000:ℚ) (9929885563758,9929985119772), powerIntervalFromScaled (206708402174838213/200000000000000000:ℚ) (10491580629743,10492299076073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/16123904000:ℚ) (30670111312019,30827463819275), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30806518246015,30965198041638)⟩,⟨powerIntervalFromScaled (978045924298270353/1000000000000000000:ℚ) (9681821636892,9682267731431), powerIntervalFromScaled (203422411880678213/200000000000000000:ℚ) (10249867698740,10250228669300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1418862068203/822319104000:ℚ) (33022546390442,33203170607093), powerIntervalFromScaled (710822292881/411159552000:ℚ) (33164536774053,33346590949101)⟩,⟨powerIntervalFromScaled (1213289432140570353/1000000000000000000:ℚ) (13247381946138,13252698881201), powerIntervalFromScaled (251050270029938213/200000000000000000:ℚ) (13919008075280,13925577265658)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30969230867444,31129497556346), powerIntervalFromScaled (345118164623/205579776000:ℚ) (31097284784478,31258803122241)⟩,⟨powerIntervalFromScaled (499545206550204351/500000000000000000:ℚ) (9986753518063,9986772380587), powerIntervalFromScaled (518807842308388249/500000000000000000:ℚ) (10551783183373,10552591909997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30806518246015,30965198041638), powerIntervalFromScaled (91823079447/54821273600:ℚ) (30943254167795,31103267247849)⟩,⟨powerIntervalFromScaled (491409575478754351/500000000000000000:ℚ) (9750724880720,9751075616687), powerIntervalFromScaled (511031048588788249/500000000000000000:ℚ) (10322505876796,10322973426424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (710822292881/411159552000:ℚ) (33164536774053,33346590949101), powerIntervalFromScaled (1424427103321/822319104000:ℚ) (33306858257333,33490348538893)⟩,⟨powerIntervalFromScaled (609310501880654351/500000000000000000:ℚ) (13332140074728,13337612408249), powerIntervalFromScaled (630385113140988249/500000000000000000:ℚ) (14008110379063,14014849232571)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (345118164623/205579776000:ℚ) (31097284784478,31258803122241), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780)⟩,⟨powerIntervalFromScaled (1002984076088858111/1000000000000000000:ℚ) (10043434164214,10043496276787), powerIntervalFromScaled (520836915324953279/500000000000000000:ℚ) (10611863178080,10612762490581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91823079447/54821273600:ℚ) (30943254167795,31103267247849), powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420)⟩,⟨powerIntervalFromScaled (987581014420558111/1000000000000000000:ℚ) (9819616520987,9819871221782), powerIntervalFromScaled (513500438756953279/500000000000000000:ℚ) (10395138400672,10395713251442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1424427103321/822319104000:ℚ) (33306858257333,33490348538893), powerIntervalFromScaled (17840120261/10278988800:ℚ) (33449510963314,33634443508380)⟩,⟨powerIntervalFromScaled (1223941423374358111/1000000000000000000:ℚ) (13416889111193,13422517596694), powerIntervalFromScaled (633139035504953279/500000000000000000:ℚ) (14097211514861,14104120839542)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780), powerIntervalFromScaled (115472489499/68526592000:ℚ) (31354254231768,31518291613972)⟩,⟨powerIntervalFromScaled (201372431798862247/200000000000000000:ℚ) (10099968694890,10100112055963), powerIntervalFromScaled (261429105603994103/250000000000000000:ℚ) (10671818769037,10672808964444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420), powerIntervalFromScaled (460970408941/274106368000:ℚ) (31217713480224,31380411153642)⟩,⟨powerIntervalFromScaled (198466298440482247/200000000000000000:ℚ) (9888494743499,9888652740293), powerIntervalFromScaled (257982094095744103/250000000000000000:ℚ) (10467763409054,10468446274995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17840120261/10278988800:ℚ) (33449510963314,33634443508380), powerIntervalFromScaled (1429992138439/822319104000:ℚ) (33592495014832,33778875989270)⟩,⟨powerIntervalFromScaled (245850133630962247/200000000000000000:ℚ) (13501627236800,13507412619324), powerIntervalFromScaled (317943714986444103/250000000000000000:ℚ) (14186309606407,14193390201539)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (115472489499/68526592000:ℚ) (31354254231768,31518291613972), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31483169967128,31648474759657)⟩,⟨powerIntervalFromScaled (1010724637070393717/1000000000000000000:ℚ) (10156374206931,10156599081752), powerIntervalFromScaled (1049743433466105893/1000000000000000000:ℚ) (10731648121478,10732729488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (460970408941/274106368000:ℚ) (31217713480224,31380411153642), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591)⟩,⟨powerIntervalFromScaled (997070561915993717/1000000000000000000:ℚ) (9957357743866,9957418375584), powerIntervalFromScaled (1036844569859505893/1000000000000000000:ℚ) (10540379050351,10541170637463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1429992138439/822319104000:ℚ) (33592495014832,33778875989270), powerIntervalFromScaled (716387327999/411159552000:ℚ) (33735810534531,33923646113063)⟩,⟨powerIntervalFromScaled (1234548715376793717/1000000000000000000:ℚ) (13586352641403,13592295657526), powerIntervalFromScaled (1277260568806705893/1000000000000000000:ℚ) (14275402785979,14282655442094)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31483169967128,31648474759657), powerIntervalFromScaled (347716772371/205579776000:ℚ) (31612373180109,31778950651512)⟩,⟨powerIntervalFromScaled (1014571485672323729/1000000000000000000:ℚ) (10212648944668,10212955590349), powerIntervalFromScaled (1053754837459950117/1000000000000000000:ℚ) (10791349410643,10792522228885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591), powerIntervalFromScaled (462825420647/274106368000:ℚ) (31493490258270,31658896618124)⟩,⟨powerIntervalFromScaled (1001798201270823729/1000000000000000000:ℚ) (10026166340703,10026203727397), powerIntervalFromScaled (1041749434121150117/1000000000000000000:ℚ) (10612983482593,10613884488863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (716387327999/411159552000:ℚ) (33735810534531,33923646113063), powerIntervalFromScaled (84444539621/48371712000:ℚ) (33879457644859,34068754011057)⟩,⟨powerIntervalFromScaled (1239835542412623729/1000000000000000000:ℚ) (13671063523367,13677164901216), powerIntervalFromScaled (1282735173414450117/1000000000000000000:ℚ) (14364489194333,14371914693232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (347716772371/205579776000:ℚ) (31612373180109,31778950651512), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049)⟩,⟨powerIntervalFromScaled (50920134012825491/50000000000000000:ℚ) (10268791162376,10269179827923), powerIntervalFromScaled (1057750608163920717/1000000000000000000:ℚ) (10850920821686,10852185362890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (462825420647/274106368000:ℚ) (31493490258270,31658896618124), powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882)⟩,⟨powerIntervalFromScaled (50325719403630491/50000000000000000:ℚ) (10094894858291,10095030909000), powerIntervalFromScaled (1046642945447220717/1000000000000000000:ℚ) (10685574873328,10686585988739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84444539621/48371712000:ℚ) (33879457644859,34068754011057), powerIntervalFromScaled (359584922779/205579776000:ℚ) (34023436468075,34214199814344)⟩,⟨powerIntervalFromScaled (62255556336575491/50000000000000000:ℚ) (13755758089485,13762018548751), powerIntervalFromScaled (1288198649693420717/1000000000000000000:ℚ) (14453566980619,14461166095382)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049), powerIntervalFromScaled (69803215249/41115955200:ℚ) (31871642447430,32040781111617)⟩,⟨powerIntervalFromScaled (511109098189687151/500000000000000000:ℚ) (10324799124197,10325270050536), powerIntervalFromScaled (1061730719450934767/1000000000000000000:ℚ) (10910360549622,10911717076885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882), powerIntervalFromScaled (464680432353/274106368000:ℚ) (31770585507617,31938724719290)⟩,⟨powerIntervalFromScaled (505609550111187151/500000000000000000:ℚ) (10163602160476,10163837513096), powerIntervalFromScaled (1051525080218234767/1000000000000000000:ℚ) (10758151399533,10759273306084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (359584922779/205579776000:ℚ) (34023436468075,34214199814344), powerIntervalFromScaled (57644888347/32892764160:ℚ) (34167747126243,34359983653815)⟩,⟨powerIntervalFromScaled (625187722949787151/500000000000000000:ℚ) (13840434554918,13846854806870), powerIntervalFromScaled (1293650973670734767/1000000000000000000:ℚ) (14542634302315,14550407797319)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (69803215249/41115955200:ℚ) (31871642447430,32040781111617), powerIntervalFromScaled (10284286123/6046464000:ℚ) (32001708705635,32172135898403)⟩,⟨powerIntervalFromScaled (25650450242420639/25000000000000000:ℚ) (10380671104077,10381224524084), powerIntervalFromScaled (133211893162479771/125000000000000000:ℚ) (10969666799258,10971115567262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (464680432353/274106368000:ℚ) (31770585507617,31938724719290), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557)⟩,⟨powerIntervalFromScaled (25397807892888139/25000000000000000:ℚ) (10232286488782,10232621773515), powerIntervalFromScaled (132049476864404771/125000000000000000:ℚ) (10830711247524,10831944619241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57644888347/32892764160:ℚ) (34167747126243,34359983653815), powerIntervalFromScaled (721952363117/411159552000:ℚ) (34312389741239,34506105660156)⟩,⟨powerIntervalFromScaled (31390711939453139/25000000000000000:ℚ) (13925091143103,13931671890608), powerIntervalFromScaled (162386515184392271/125000000000000000:ℚ) (14631689325156,14639637956086)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (32001708705635,32172135898403), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558)⟩,⟨powerIntervalFromScaled (255133754169233271/250000000000000000:ℚ) (10300079994127,10300514560977), powerIntervalFromScaled (541418993003213441/500000000000000000:ℚ) (11227269724158,11229124435864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442)⟩,⟨powerIntervalFromScaled (252831733338633271/250000000000000000:ℚ) (10165178654886,10165416293804), powerIntervalFromScaled (537682069697413441/500000000000000000:ℚ) (11114731644742,11116407962611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721952363117/411159552000:ℚ) (34312389741239,34506105660156), powerIntervalFromScaled (181183720169/102789888000:ℚ) (34602671328257,34799364695195)⟩,⟨powerIntervalFromScaled (312900780059333271/250000000000000000:ℚ) (13860205009170,13866662676700), powerIntervalFromScaled (659600971235063441/500000000000000000:ℚ) (14962295530366,14970901074548)⟩⟩])

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32524853606678,32700487965763)⟩,⟨powerIntervalFromScaled (513983364797215417/500000000000000000:ℚ) (10409361366905,10409957314554), powerIntervalFromScaled (1090746868794175177/1000000000000000000:ℚ) (11346743468134,11348789331977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951)⟩,⟨powerIntervalFromScaled (510283251176965417/500000000000000000:ℚ) (10300542221931,10300977467897), powerIntervalFromScaled (1085115677312975177/1000000000000000000:ℚ) (11261636621346,11263546133083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (181183720169/102789888000:ℚ) (34602671328257,34799364695195), powerIntervalFromScaled (145503479647/82231910400:ℚ) (34894282200328,35093977960938)⟩,⟨powerIntervalFromScaled (630981682227915417/500000000000000000:ℚ) (14027396950572,14034172635238), powerIntervalFromScaled (1330095868311675177/1000000000000000000:ℚ) (15142353258189,15151320984694)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32524853606678,32700487965763), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690)⟩,⟨powerIntervalFromScaled (517667554931275261/500000000000000000:ℚ) (10518066576680,10518824680923), powerIntervalFromScaled (1098592641091626619/1000000000000000000:ℚ) (11465653564188,11467891463668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107)⟩,⟨powerIntervalFromScaled (514879800265425261/500000000000000000:ℚ) (10435778969976,10436414176436), powerIntervalFromScaled (1094821295933326619/1000000000000000000:ℚ) (11408446912762,11410592204367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145503479647/82231910400:ℚ) (34894282200328,35093977960938), powerIntervalFromScaled (365149957897/205579776000:ℚ) (35187223325633,35389946495671)⟩,⟨powerIntervalFromScaled (636138984613775261/500000000000000000:ℚ) (14194473322017,14201569650088), powerIntervalFromScaled (1340944763489726619/1000000000000000000:ℚ) (15322334140969,15331666954688)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690), powerIntervalFromScaled (177431471839/102789888000:ℚ) (33052611154816,33233537913459)⟩,⟨powerIntervalFromScaled (8145624748952103/7812500000000000:ℚ) (10626182337293,10627103311406), powerIntervalFromScaled (221275019824231943/200000000000000000:ℚ) (11583986045734,11586416797840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107), powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567)⟩,⟨powerIntervalFromScaled (32465814274136537/31250000000000000:ℚ) (10570875310306,10571712770309), powerIntervalFromScaled (220896162246391943/200000000000000000:ℚ) (11555148398018,11557531992011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (365149957897/205579776000:ℚ) (35187223325633,35389946495671), powerIntervalFromScaled (733082433353/411159552000:ℚ) (35481495669360,35687271334504)⟩,⟨powerIntervalFromScaled (40079586275630287/31250000000000000:ℚ) (14361420342563,14368839874203), powerIntervalFromScaled (270349688245131943/200000000000000000:ℚ) (15502223842752,15511924579361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (33052611154816,33233537913459), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (524940557740687231/500000000000000000:ℚ) (10733695512123,10734780007325), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (524002850690837231/500000000000000000:ℚ) (10705817794569,10706859741019), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (733082433353/411159552000:ℚ) (35481495669360,35687271334504), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35777100193722,35985953509400)⟩,⟨powerIntervalFromScaled (646384783467887231/500000000000000000:ℚ) (14528224356015,14535969585531), powerIntervalFromScaled (1362506716278383797/1000000000000000000:ℚ) (15682008151485,15692079577679)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T12Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T12Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T12Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T12Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T12Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T12Pack4Fast.wy smallRowParametersB9T12Pack4Fast.wz smallRowParametersB9T12Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T13Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)]⟩,(5977917273129/8000000000000:ℚ),(5570565273129/8000000000000:ℚ),(-4769/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (747574441/6424368000:ℚ) (88066933827,89981791536)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (88066933827,89981791536), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (107120877007490771/250000000000000000:ℚ) (2909829181631,2914952177248), powerIntervalFromScaled (873455515436596209/1000000000000000000:ℚ) (8211265652237,8213571846638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (97335622467490771/250000000000000000:ℚ) (2530863355778,2535823280162), powerIntervalFromScaled (852549878750496209/1000000000000000000:ℚ) (7926564557528,7929189470720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273), powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877)⟩,⟨powerIntervalFromScaled (91771805418365771/250000000000000000:ℚ) (2322917428328,2327754182003), powerIntervalFromScaled (847726329579796209/1000000000000000000:ℚ) (7861324167274,7864020084951)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766)⟩,⟨powerIntervalFromScaled (185611286163866113/250000000000000000:ℚ) (6480477495786,6484484393964), powerIntervalFromScaled (211787890784262687/250000000000000000:ℚ) (7853561503701,7856265818707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417)⟩,⟨powerIntervalFromScaled (175563136397591113/250000000000000000:ℚ) (5975839831360,5980225486011), powerIntervalFromScaled (202053543102262687/250000000000000000:ℚ) (7333327857051,7336569487034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330)⟩,⟨powerIntervalFromScaled (168362069174766113/250000000000000000:ℚ) (5622174981487,5626790186532), powerIntervalFromScaled (196512740104612687/250000000000000000:ℚ) (7042247714049,7045767285712)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766), powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427)⟩,⟨powerIntervalFromScaled (156526933810298619/200000000000000000:ℚ) (6997709728007,7001270333796), powerIntervalFromScaled (835392765452296449/1000000000000000000:ℚ) (7695278950424,7698152091915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417), powerIntervalFromScaled (12343386803/25697472000:ℚ) (1992492345413,2007156435679)⟩,⟨powerIntervalFromScaled (148500367765258619/200000000000000000:ℚ) (6481198329653,6485204645711), powerIntervalFromScaled (795355647304696449/1000000000000000000:ℚ) (7164000401443,7167405759874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792)⟩,⟨powerIntervalFromScaled (142015360722998619/200000000000000000:ℚ) (6073068979704,6077386226167), powerIntervalFromScaled (766636717648696449/1000000000000000000:ℚ) (6790328893667,6794075209314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588)⟩,⟨powerIntervalFromScaled (785945909359440109/1000000000000000000:ℚ) (7040876850130,7044397690803), powerIntervalFromScaled (104763555891115071/125000000000000000:ℚ) (7731744360933,7734579015283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (1992492345413,2007156435679), powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195)⟩,⟨powerIntervalFromScaled (746275825698740109/1000000000000000000:ℚ) (6529238878036,6533206141573), powerIntervalFromScaled (99763315891677571/125000000000000000:ℚ) (7200121006083,7203491911804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792), powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427)⟩,⟨powerIntervalFromScaled (709995952475540109/1000000000000000000:ℚ) (6072061759773,6076379726316), powerIntervalFromScaled (95720009300590071/125000000000000000:ℚ) (6779021637464,6782777822017)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099)⟩,⟨powerIntervalFromScaled (798299534634678621/1000000000000000000:ℚ) (7202657440667,7206025917367), powerIntervalFromScaled (12898708101105857/15625000000000000:ℚ) (7563130905129,7566141451875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2355034284006,2370564584512)⟩,⟨powerIntervalFromScaled (759014657093378621/1000000000000000000:ℚ) (6692214789862,6696045841245), powerIntervalFromScaled (24561060490364839/31250000000000000:ℚ) (7040981586810,7044502330542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362)⟩,⟨powerIntervalFromScaled (720718867708378621/1000000000000000000:ℚ) (6206100585644,6210320649996), powerIntervalFromScaled (11714740912424607/15625000000000000:ℚ) (6573477126467,6577407983230)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085)⟩,⟨powerIntervalFromScaled (796677335962184417/1000000000000000000:ℚ) (7181347811834,7184736656159), powerIntervalFromScaled (823748958259462577/1000000000000000000:ℚ) (7539543498347,7542578226831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2355034284006,2370564584512), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509)⟩,⟨powerIntervalFromScaled (757881595319784417/1000000000000000000:ℚ) (6677667845358,6681511286529), powerIntervalFromScaled (784558964584662577/1000000000000000000:ℚ) (7022785759022,7026323311020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481)⟩,⟨powerIntervalFromScaled (717510519222584417/1000000000000000000:ℚ) (6165899382897,6170149247123), powerIntervalFromScaled (746326945617362577/1000000000000000000:ℚ) (6529890366453,6533857096922)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706)⟩,⟨powerIntervalFromScaled (79399032089731873/100000000000000000:ℚ) (7146094054519,7149516396422), powerIntervalFromScaled (205229875081902863/250000000000000000:ℚ) (7501850641355,7504923794259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768)⟩,⟨powerIntervalFromScaled (75578863809111873/100000000000000000:ℚ) (6650823283025,6654689469476), powerIntervalFromScaled (195551774062952863/250000000000000000:ℚ) (6992141727067,6995707434489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3039745033088,3056243112114)⟩,⟨powerIntervalFromScaled (71328263225651873/100000000000000000:ℚ) (6113048430372,6117336903103), powerIntervalFromScaled (185473383235752863/250000000000000000:ℚ) (6473465381297,6477477936252)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836)⟩,⟨powerIntervalFromScaled (395120422395306591/500000000000000000:ℚ) (7096991759958,7100460345268), powerIntervalFromScaled (81703154903743903/100000000000000000:ℚ) (7450153686293,7453279100810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607)⟩,⟨powerIntervalFromScaled (376369550106756591/500000000000000000:ℚ) (6611770220646,6615669220967), powerIntervalFromScaled (77890198182603903/100000000000000000:ℚ) (6949148301163,6952753188021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3039745033088,3056243112114), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265)⟩,⟨powerIntervalFromScaled (354019127173856591/500000000000000000:ℚ) (6047689321612,6052024639841), powerIntervalFromScaled (73644654140783903/100000000000000000:ℚ) (6404350918000,6408418648166)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000)⟩,⟨powerIntervalFromScaled (192546030376544511/250000000000000000:ℚ) (6836144831327,6839850885201), powerIntervalFromScaled (205207619432765939/250000000000000000:ℚ) (7500665680745,7503740037245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788)⟩,⟨powerIntervalFromScaled (183600897481844511/250000000000000000:ℚ) (6378488851217,6382576955072), powerIntervalFromScaled (195847502335315939/250000000000000000:ℚ) (7007549425088,7011100999921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224)⟩,⟨powerIntervalFromScaled (171283072195944511/250000000000000000:ℚ) (5764817896810,5769344221356), powerIntervalFromScaled (184683018605865939/250000000000000000:ℚ) (6433322712762,6437367442888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000), powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898)⟩,⟨powerIntervalFromScaled (47276671514499301/62500000000000000:ℚ) (6659004129377,6662863400546), powerIntervalFromScaled (806668057816115623/1000000000000000000:ℚ) (7312902338140,7316164016019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788), powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459)⟩,⟨powerIntervalFromScaled (45175110704743051/62500000000000000:ℚ) (6232243558078,6236444044361), powerIntervalFromScaled (770928482798815623/1000000000000000000:ℚ) (6845770764587,6849468303790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227)⟩,⟨powerIntervalFromScaled (41794830462443051/62500000000000000:ℚ) (5564736805764,5569386352216), powerIntervalFromScaled (721682594248815623/1000000000000000000:ℚ) (6218192243222,6222403271768)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3692751437052,3709511026745)⟩,⟨powerIntervalFromScaled (351289467831623787/500000000000000000:ℚ) (5979885918334,5984268770918), powerIntervalFromScaled (799804422412873797/1000000000000000000:ℚ) (7222443731132,7225793215845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308)⟩,⟨powerIntervalFromScaled (337297368503473787/500000000000000000:ℚ) (5636121776450,5640728516506), powerIntervalFromScaled (766202244157673797/1000000000000000000:ℚ) (6784724161762,6788475372539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4617574501508,4633821524220)⟩,⟨powerIntervalFromScaled (305073942957873787/500000000000000000:ℚ) (4869229848627,4874225481499), powerIntervalFromScaled (712122644191373797/1000000000000000000:ℚ) (6098572884573,6102871818667)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3692751437052,3709511026745), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374)⟩,⟨powerIntervalFromScaled (81267966034473919/125000000000000000:ℚ) (5341036322647,5345811486969), powerIntervalFromScaled (93348736064307871/125000000000000000:ℚ) (6535791184927,6539753082961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105)⟩,⟨powerIntervalFromScaled (78701785787836419/125000000000000000:ℚ) (5097154572956,5102051460463), powerIntervalFromScaled (89850026813407871/125000000000000000:ℚ) (6182049659761,6186287597012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4617574501508,4633821524220), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5435258634567,5450342059269)⟩,⟨powerIntervalFromScaled (69226415910786419/125000000000000000:ℚ) (4228394090763,4233583428695), powerIntervalFromScaled (81788447758607871/125000000000000000:ℚ) (5390935344135,5395683624797)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (340313574787962769/500000000000000000:ℚ) (5709684763245,5714246043933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (330038590382312769/500000000000000000:ℚ) (5460317278608,5465027087133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5435258634567,5450342059269), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (192823586526867907/500000000000000000:ℚ) (2495950015090,2500891018016), powerIntervalFromScaled (292082068271762769/500000000000000000:ℚ) (4570143304040,4575245333989)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (407138696067/625000000000:ℚ) (5356338435819,5361105426250)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796)⟩,⟨powerIntervalFromScaled (79700865214579513/500000000000000000:ℚ) (689183067370,691814824901), powerIntervalFromScaled (678018513598896209/1000000000000000000:ℚ) (5677836742135,5682417870493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452231979237796209/1000000000000000000:ℚ) (3147690234893,3152878983956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843)⟩,⟨powerIntervalFromScaled (121948577248279513/500000000000000000:ℚ) (1280537958354,1284293662999), powerIntervalFromScaled (748562302403596209/1000000000000000000:ℚ) (6558398376637,6562341690525)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543)⟩,⟨powerIntervalFromScaled (420376337541082697/1000000000000000000:ℚ) (2829981440346,2835076257275), powerIntervalFromScaled (357532730624247427/500000000000000000:ℚ) (6135317398456,6139589682324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173)⟩,⟨powerIntervalFromScaled (196290611776482697/1000000000000000000:ℚ) (933302869272,936462138512), powerIntervalFromScaled (227351492055747427/500000000000000000:ℚ) (3172773946241,3177968101112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435)⟩,⟨powerIntervalFromScaled (490365129083682697/1000000000000000000:ℚ) (3541639219208,3546881346966), powerIntervalFromScaled (388343758568847427/500000000000000000:ℚ) (6920388759452,6924019643334)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22355113016200,22437382827543), powerIntervalFromScaled (25230546241/17131648000:ℚ) (23345288659598,23435839946822)⟩,⟨powerIntervalFromScaled (2803426844746519/5000000000000000:ℚ) (4305059346426,4310232413395), powerIntervalFromScaled (721367374161369573/1000000000000000000:ℚ) (6214236436605,6218450424919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912)⟩,⟨powerIntervalFromScaled (1511928802269519/5000000000000000:ℚ) (1751357197750,1755710281970), powerIntervalFromScaled (442862313370369573/1000000000000000000:ℚ) (3053146150001,3058311944110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23907929167569,24003272888970)⟩,⟨powerIntervalFromScaled (3108993127455519/5000000000000000:ℚ) (5005251480281,5010189967589), powerIntervalFromScaled (778110668376169573/1000000000000000000:ℚ) (6938867117377,6942481317349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (23345288659598,23435839946822), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786)⟩,⟨powerIntervalFromScaled (151563668780240771/250000000000000000:ℚ) (4824039491017,4829052918933), powerIntervalFromScaled (772783377002865429/1000000000000000000:ℚ) (6869776353998,6873452575038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268)⟩,⟨powerIntervalFromScaled (82502248597840771/250000000000000000:ℚ) (1989182057515,1993764491587), powerIntervalFromScaled (475562262951065429/1000000000000000000:ℚ) (3386986743359,3392215771866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23907929167569,24003272888970), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049)⟩,⟨powerIntervalFromScaled (165629681479515771/250000000000000000:ℚ) (5489761552352,5494454653695), powerIntervalFromScaled (824367019029165429/1000000000000000000:ℚ) (7547784923112,7550811214435)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25395810600191,25504117946192)⟩,⟨powerIntervalFromScaled (81430357034524653/125000000000000000:ℚ) (5356589269214,5361356125139), powerIntervalFromScaled (102982861745321549/125000000000000000:ℚ) (7541062542129,7544095716455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673)⟩,⟨powerIntervalFromScaled (44586025520312153/125000000000000000:ℚ) (2227688101884,2232459723475), powerIntervalFromScaled (63418690601334049/125000000000000000:ℚ) (3721725705039,3726970983583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261)⟩,⟨powerIntervalFromScaled (87822658120987153/125000000000000000:ℚ) (5979914796590,5984297629161), powerIntervalFromScaled (108750539671184049/125000000000000000:ℚ) (8164049180766,8166409218483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25395810600191,25504117946192), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884)⟩,⟨powerIntervalFromScaled (696237380067241411/1000000000000000000:ℚ) (5901426916863,5905863406910), powerIntervalFromScaled (874591753844404101/1000000000000000000:ℚ) (8226829403460,8229117764943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473)⟩,⟨powerIntervalFromScaled (382408308812541411/1000000000000000000:ℚ) (2465474558201,2470398475992), powerIntervalFromScaled (538207244203304101/1000000000000000000:ℚ) (4055976660438,4061195300270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252)⟩,⟨powerIntervalFromScaled (741972144119541411/1000000000000000000:ℚ) (6474464544921,6478476294497), powerIntervalFromScaled (915006749981204101/1000000000000000000:ℚ) (8786376762208,8787996753160)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26995437914455,27118130063132)⟩,⟨powerIntervalFromScaled (771803816591674201/1000000000000000000:ℚ) (6857095839114,6860783335992), powerIntervalFromScaled (434976881722770529/500000000000000000:ℚ) (8163358177847,8165719000670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503)⟩,⟨powerIntervalFromScaled (438332375818574201/1000000000000000000:ℚ) (3007762402721,3012915703342), powerIntervalFromScaled (261707887891320529/500000000000000000:ℚ) (3894631348817,3899867956918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27366484859029,27492577062489)⟩,⟨powerIntervalFromScaled (811855399173474201/1000000000000000000:ℚ) (7381502117627,7384696143641), powerIntervalFromScaled (453699231690620529/500000000000000000:ℚ) (8680160146792,8681911013381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26995437914455,27118130063132), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300)⟩,⟨powerIntervalFromScaled (794537231067995951/1000000000000000000:ℚ) (7153265131298,7156680679372), powerIntervalFromScaled (223598120501772793/250000000000000000:ℚ) (8499529207129,8501498379589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503), powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887)⟩,⟨powerIntervalFromScaled (451030854213995951/1000000000000000000:ℚ) (3135519916477,3140705940201), powerIntervalFromScaled (134388827441447793/250000000000000000:ℚ) (4048822210483,4054041843562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27366484859029,27492577062489), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388)⟩,⟨powerIntervalFromScaled (831641925525395951/1000000000000000000:ℚ) (7645002689441,7647928491052), powerIntervalFromScaled (232198808078972793/250000000000000000:ℚ) (8979901341586,8981278197254)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300), powerIntervalFromScaled (54910733537/34263296000:ℚ) (28091411062621,28224212672085)⟩,⟨powerIntervalFromScaled (25536480874847643/31250000000000000:ℚ) (7451958007269,7455081606337), powerIntervalFromScaled (229683559731650219/250000000000000000:ℚ) (8838562508420,8840117527455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716)⟩,⟨powerIntervalFromScaled (3620962257265817/7812500000000000:ℚ) (3262406415615,3267617593287), powerIntervalFromScaled (137862963247425219/250000000000000000:ℚ) (4202178933296,4207373382422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611)⟩,⟨powerIntervalFromScaled (26601710891791393/31250000000000000:ℚ) (7909030819551,7911674890981), powerIntervalFromScaled (237505797444800219/250000000000000000:ℚ) (9280410299310,9281397890842)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (28091411062621,28224212672085), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542)⟩,⟨powerIntervalFromScaled (839692887624490937/1000000000000000000:ℚ) (7753044729389,7755856789092), powerIntervalFromScaled (942977504276043821/1000000000000000000:ℚ) (9180326030971,9181444827088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716), powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572)⟩,⟨powerIntervalFromScaled (475687619556190937/1000000000000000000:ℚ) (3388287290315,3393516470307), powerIntervalFromScaled (565103555679043821/1000000000000000000:ℚ) (4354562181675,4359723706869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790)⟩,⟨powerIntervalFromScaled (870692285065090937/1000000000000000000:ℚ) (8173454579409,8175803922605), powerIntervalFromScaled (971080611300843821/1000000000000000000:ℚ) (9581550161712,9582133778927)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542), powerIntervalFromScaled (167698627981/102789888000:ℚ) (29211123803501,29354457361368)⟩,⟨powerIntervalFromScaled (862112358157102219/1000000000000000000:ℚ) (8056399252934,8058880592444), powerIntervalFromScaled (967120778851261673/1000000000000000000:ℚ) (9524691182412,9525352119491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320)⟩,⟨powerIntervalFromScaled (487642536192602219/1000000000000000000:ℚ) (3513032859939,3518273302907), powerIntervalFromScaled (578508601446461673/1000000000000000000:ℚ) (4505837156784,4510958481537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441)⟩,⟨powerIntervalFromScaled (889952981673102219/1000000000000000000:ℚ) (8438145304297,8440187425734), powerIntervalFromScaled (991965804958561673/1000000000000000000:ℚ) (9883187203830,9883352676667)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (29211123803501,29354457361368), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158)⟩,⟨powerIntervalFromScaled (88442445472751549/100000000000000000:ℚ) (8361898992098,8364030839585), powerIntervalFromScaled (991162593044249447/1000000000000000000:ℚ) (9871532621223,9871714496126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882)⟩,⟨powerIntervalFromScaled (49934627838741549/100000000000000000:ℚ) (3636518090148,3641763463365), powerIntervalFromScaled (591665206116649447/1000000000000000000:ℚ) (4655873357388,4660947662847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866)⟩,⟨powerIntervalFromScaled (90903531358391549/100000000000000000:ℚ) (8702977432010,8704700339333), powerIntervalFromScaled (1012677110215049447/1000000000000000000:ℚ) (10184924381649,10185190686203)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158), powerIntervalFromScaled (10039120903/6046464000:ℚ) (30354656778126,30508950534629)⟩,⟨powerIntervalFromScaled (906627858440078687/1000000000000000000:ℚ) (8669424608416,8671188600332), powerIntervalFromScaled (1015101505775165943/1000000000000000000:ℚ) (10220410110196,10220728068183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988)⟩,⟨powerIntervalFromScaled (510797234127678687/1000000000000000000:ℚ) (3758622340952,3763866712278), powerIntervalFromScaled (604571616611065943/1000000000000000000:ℚ) (4804544365172,4809565284031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030)⟩,⟨powerIntervalFromScaled (927937783680478687/1000000000000000000:ℚ) (8967828355301,8969220553832), powerIntervalFromScaled (1033212896815265943/1000000000000000000:ℚ) (10486721538132,10487432719217)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (30354656778126,30508950534629), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809)⟩,⟨powerIntervalFromScaled (928721275453658111/1000000000000000000:ℚ) (8978859818891,8980237999082), powerIntervalFromScaled (519468051739065417/500000000000000000:ℚ) (10571320004735,10572158134583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921)⟩,⟨powerIntervalFromScaled (521993818879158111/1000000000000000000:ℚ) (3879229141576,3884466973094), powerIntervalFromScaled (308613054944665417/500000000000000000:ℚ) (4951727651471,4956689261581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030), powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420)⟩,⟨powerIntervalFromScaled (946658921558058111/1000000000000000000:ℚ) (9232578286603,9233628775734), powerIntervalFromScaled (526785781869615417/500000000000000000:ℚ) (10788619512143,10789788138364)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809), powerIntervalFromScaled (345779751757/205579776000:ℚ) (31227986400004,31390784773478)⟩,⟨powerIntervalFromScaled (968837287762093717/1000000000000000000:ℚ) (9549325396562,9549952893856), powerIntervalFromScaled (258241434591644103/250000000000000000:ℚ) (10483072914533,10483778642363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26994545844477,27117229846941)⟩,⟨powerIntervalFromScaled (551068326323693717/1000000000000000000:ℚ) (4197922556177,4203117813227), powerIntervalFromScaled (151402561428219103/250000000000000000:ℚ) (4816572042412,4821588352956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591)⟩,⟨powerIntervalFromScaled (983331134272593717/1000000000000000000:ℚ) (9758124635253,9758465089052), powerIntervalFromScaled (261458968344469103/250000000000000000:ℚ) (10673591948677,10674584839278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (31227986400004,31390784773478), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208)⟩,⟨powerIntervalFromScaled (48998200112300491/50000000000000000:ℚ) (9709491371399,9709899256001), powerIntervalFromScaled (1044637510429550117/1000000000000000000:ℚ) (10655807123735,10656773000873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26994545844477,27117229846941), powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232)⟩,⟨powerIntervalFromScaled (27830997334665491/50000000000000000:ℚ) (4259666056779,4264848994858), powerIntervalFromScaled (611599503231950117/1000000000000000000:ℚ) (4886113236863,4891102067820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591), powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882)⟩,⟨powerIntervalFromScaled (49635453727845491/50000000000000000:ℚ) (9893975864570,9894126136565), powerIntervalFromScaled (1055724049496950117/1000000000000000000:ℚ) (10820694828866,10821912772099)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31522089480142,31687777381208), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31817691197383,31986296099887)⟩,⟨powerIntervalFromScaled (24776567824200639/25000000000000000:ℚ) (9870083665472,9870267578193), powerIntervalFromScaled (1056282218277934767/1000000000000000000:ℚ) (10829017251197,10830248012688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738)⟩,⟨powerIntervalFromScaled (14052682202280639/25000000000000000:ℚ) (4320971635447,4326141080395), powerIntervalFromScaled (617524643063034767/1000000000000000000:ℚ) (4955216640292,4960176768136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557)⟩,⟨powerIntervalFromScaled (25051026652103139/25000000000000000:ℚ) (10029702000581,10029744446546), powerIntervalFromScaled (1065566867744934767/1000000000000000000:ℚ) (10967746245189,10969192018906)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31817691197383,31986296099887), powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948)⟩,⟨powerIntervalFromScaled (250533316462933271/250000000000000000:ℚ) (10031044359692,10031088726941), powerIntervalFromScaled (533949848022713441/500000000000000000:ℚ) (11002689447948,11004189775814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447)⟩,⟨powerIntervalFromScaled (141882540263333271/250000000000000000:ℚ) (4381826046333,4386980871916), powerIntervalFromScaled (311692730747663441/500000000000000000:ℚ) (5023868390764,5028798643857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442)⟩,⟨powerIntervalFromScaled (252831733338633271/250000000000000000:ℚ) (10165178654886,10165416293804), powerIntervalFromScaled (537682069697413441/500000000000000000:ℚ) (11114731644742,11116407962611)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948), powerIntervalFromScaled (117237535499/68526592000:ℚ) (32413395395312,32587917071403)⟩,⟨powerIntervalFromScaled (506587754105365417/500000000000000000:ℚ) (10192216252541,10192493156823), powerIntervalFromScaled (1079489779358175177/1000000000000000000:ℚ) (11176810014250,11178584537561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410)⟩,⟨powerIntervalFromScaled (286444188823215417/500000000000000000:ℚ) (4442216259324,4447355386773), powerIntervalFromScaled (629181756458875177/1000000000000000000:ℚ) (5092054836345,5096954094483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951)⟩,⟨powerIntervalFromScaled (510283251176965417/500000000000000000:ℚ) (10300542221931,10300977467897), powerIntervalFromScaled (1085115677312975177/1000000000000000000:ℚ) (11261636621346,11263546133083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (32413395395312,32587917071403), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876)⟩,⟨powerIntervalFromScaled (512094644362975261/500000000000000000:ℚ) (10353770057671,10354283705126), powerIntervalFromScaled (1091052305310226619/1000000000000000000:ℚ) (11351365395894,11353418690841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760)⟩,⟨powerIntervalFromScaled (289090875722375261/500000000000000000:ℚ) (4502129455809,4507251853358), powerIntervalFromScaled (634913327498626619/1000000000000000000:ℚ) (5159762531129,5164629725086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107)⟩,⟨powerIntervalFromScaled (514879800265425261/500000000000000000:ℚ) (10435778969976,10436414176436), powerIntervalFromScaled (1094821295933326619/1000000000000000000:ℚ) (11408446912762,11410592204367)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876), powerIntervalFromScaled (354679033867/205579776000:ℚ) (33015108656498,33195658046640)⟩,⟨powerIntervalFromScaled (16174600897232331/15625000000000000:ℚ) (10515692721178,10516447267109), powerIntervalFromScaled (220517422487851943/200000000000000000:ℚ) (11526342180646,11528678770618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760), powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736)⟩,⟨powerIntervalFromScaled (4557891386764603/7812500000000000:ℚ) (4561553024645,4566657707063), powerIntervalFromScaled (128115995149771943/200000000000000000:ℚ) (5226978231449,5231812342514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107), powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567)⟩,⟨powerIntervalFromScaled (32465814274136537/31250000000000000:ℚ) (10570875310306,10571712770309), powerIntervalFromScaled (220896162246391943/200000000000000000:ℚ) (11555148398018,11557531992011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (33015108656498,33195658046640), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (523065432824787231/500000000000000000:ℚ) (10677971330741,10678970879708), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (294286616173587231/500000000000000000:ℚ) (4620474558309,4625560586424), powerIntervalFromScaled (646181503908583797/1000000000000000000:ℚ) (5293688892267,5298488951778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (524002850690837231/500000000000000000:ℚ) (10705817794569,10706859741019), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T13Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T13Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689), powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523)⟩,⟨powerIntervalFromScaled (94790572702215771/250000000000000000:ℚ) (2435049814662,2439956140005), powerIntervalFromScaled (323491679194447427/500000000000000000:ℚ) (5303260150118,5308055225543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (297123300688,301910284696), powerIntervalFromScaled (649651937/2141456000:ℚ) (724999122365,733698726102)⟩,⟨powerIntervalFromScaled (113433984137740771/250000000000000000:ℚ) (3162949802275,3168141873733), powerIntervalFromScaled (348497424212697427/500000000000000000:ℚ) (5910781374237,5915211546836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (345358792395,350683023273), powerIntervalFromScaled (2782517559/8565824000:ℚ) (842696687899,852225646104)⟩,⟨powerIntervalFromScaled (110470811137690771/250000000000000000:ℚ) (3043319187310,3048482358252), powerIntervalFromScaled (346085649627347427/500000000000000000:ℚ) (5851291780232,5855761767929)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (243507777663029513/500000000000000000:ℚ) (3506455464510,3511695473260), powerIntervalFromScaled (735603983117296209/1000000000000000000:ℚ) (6393680856097,6397757010006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (724999122365,733698726102), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (293527394759229513/500000000000000000:ℚ) (4603121537414,4608213171227), powerIntervalFromScaled (809762296582796209/1000000000000000000:ℚ) (7353797808911,7357019266137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (842696687899,852225646104), powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877)⟩,⟨powerIntervalFromScaled (282399760660979513/500000000000000000:ℚ) (4351149998530,4356312345118), powerIntervalFromScaled (797992540029396209/1000000000000000000:ℚ) (7198623160445,7201995499983)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982)⟩,⟨powerIntervalFromScaled (147264538633466113/250000000000000000:ℚ) (4626020641401,4631104858322), powerIntervalFromScaled (177122041428987687/250000000000000000:ℚ) (6053287790631,6057619135444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417)⟩,⟨powerIntervalFromScaled (175563136397591113/250000000000000000:ℚ) (5975839831360,5980225486011), powerIntervalFromScaled (202053543102262687/250000000000000000:ℚ) (7333327857051,7336569487034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330)⟩,⟨powerIntervalFromScaled (168362069174766113/250000000000000000:ℚ) (5622174981487,5626790186532), powerIntervalFromScaled (196512740104612687/250000000000000000:ℚ) (7042247714049,7045767285712)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454)⟩,⟨powerIntervalFromScaled (124526958949758619/200000000000000000:ℚ) (5015058796871,5019992958695), powerIntervalFromScaled (682399115268296449/1000000000000000000:ℚ) (5731349962225,5735897596511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1769042435286,1783025779417), powerIntervalFromScaled (12343386803/25697472000:ℚ) (1992492345413,2007156435679)⟩,⟨powerIntervalFromScaled (148500367765258619/200000000000000000:ℚ) (6481198329653,6485204645711), powerIntervalFromScaled (795355647304696449/1000000000000000000:ℚ) (7164000401443,7167405759874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2056231731846,2071068468330), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792)⟩,⟨powerIntervalFromScaled (142015360722998619/200000000000000000:ℚ) (6073068979704,6077386226167), powerIntervalFromScaled (766636717648696449/1000000000000000000:ℚ) (6790328893667,6794075209314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617)⟩,⟨powerIntervalFromScaled (619676035556540109/1000000000000000000:ℚ) (4980382957005,4985332289674), powerIntervalFromScaled (84804256452652571/125000000000000000:ℚ) (5682906175777,5687484161854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (1992492345413,2007156435679), powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195)⟩,⟨powerIntervalFromScaled (746275825698740109/1000000000000000000:ℚ) (6529238878036,6533206141573), powerIntervalFromScaled (99763315891677571/125000000000000000:ℚ) (7200121006083,7203491911804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2315956872700,2331406787792), powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427)⟩,⟨powerIntervalFromScaled (709995952475540109/1000000000000000000:ℚ) (6072061759773,6076379726316), powerIntervalFromScaled (95720009300590071/125000000000000000:ℚ) (6779021637464,6782777822017)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944)⟩,⟨powerIntervalFromScaled (629026657150178621/1000000000000000000:ℚ) (5090226530125,5095126636387), powerIntervalFromScaled (20609432437264839/31250000000000000:ℚ) (5453386054495,5458099763082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2230512852271,2245776467195), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2355034284006,2370564584512)⟩,⟨powerIntervalFromScaled (759014657093378621/1000000000000000000:ℚ) (6692214789862,6696045841245), powerIntervalFromScaled (24561060490364839/31250000000000000:ℚ) (7040981586810,7044502330542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2592618025236,2608575199427), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362)⟩,⟨powerIntervalFromScaled (720718867708378621/1000000000000000000:ℚ) (6206100585644,6210320649996), powerIntervalFromScaled (11714740912424607/15625000000000000:ℚ) (6573477126467,6577407983230)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539)⟩,⟨powerIntervalFromScaled (624491177416784417/1000000000000000000:ℚ) (5036853556458,5041778008053), powerIntervalFromScaled (654693907019762577/1000000000000000000:ℚ) (5395572375464,5400318124378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2355034284006,2370564584512), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509)⟩,⟨powerIntervalFromScaled (757881595319784417/1000000000000000000:ℚ) (6677667845358,6681511286529), powerIntervalFromScaled (784558964584662577/1000000000000000000:ℚ) (7022785759022,7026323311020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2737354473679,2753522478362), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481)⟩,⟨powerIntervalFromScaled (717510519222584417/1000000000000000000:ℚ) (6165899382897,6170149247123), powerIntervalFromScaled (746326945617362577/1000000000000000000:ℚ) (6529890366453,6533857096922)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539), powerIntervalFromScaled (33820147243/51394944000:ℚ) (3982549781167,3999251000656)⟩,⟨powerIntervalFromScaled (61898184340231873/100000000000000000:ℚ) (4972258147407,4977210985083), powerIntervalFromScaled (162228503115402863/250000000000000000:ℚ) (5326327435004,5331110397486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2483254253034,2499027824509), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768)⟩,⟨powerIntervalFromScaled (75578863809111873/100000000000000000:ℚ) (6650823283025,6654689469476), powerIntervalFromScaled (195551774062952863/250000000000000000:ℚ) (6992141727067,6995707434489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2886389886122,2902738585481), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3039745033088,3056243112114)⟩,⟨powerIntervalFromScaled (71328263225651873/100000000000000000:ℚ) (6113048430372,6117336903103), powerIntervalFromScaled (185473383235752863/250000000000000000:ℚ) (6473465381297,6477477936252)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (3982549781167,3999251000656), powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285)⟩,⟨powerIntervalFromScaled (306251104822856591/500000000000000000:ℚ) (4896621617251,4901606172659), powerIntervalFromScaled (64216606659993903/100000000000000000:ℚ) (5245840646168,5250665251458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2615190628906,2631183053768), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607)⟩,⟨powerIntervalFromScaled (376369550106756591/500000000000000000:ℚ) (6611770220646,6615669220967), powerIntervalFromScaled (77890198182603903/100000000000000000:ℚ) (6949148301163,6952753188021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3039745033088,3056243112114), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265)⟩,⟨powerIntervalFromScaled (354019127173856591/500000000000000000:ℚ) (6047689321612,6052024639841), powerIntervalFromScaled (73644654140783903/100000000000000000:ℚ) (6404350918000,6408418648166)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146)⟩,⟨powerIntervalFromScaled (146816566147894511/250000000000000000:ℚ) (4605537083194,4610627942267), powerIntervalFromScaled (160799177154290939/250000000000000000:ℚ) (5258108856539,5262927227360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2750860943917,2767046816607), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788)⟩,⟨powerIntervalFromScaled (183600897481844511/250000000000000000:ℚ) (6378488851217,6382576955072), powerIntervalFromScaled (195847502335315939/250000000000000000:ℚ) (7007549425088,7011100999921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3197440293095,3214055275265), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224)⟩,⟨powerIntervalFromScaled (171283072195944511/250000000000000000:ℚ) (5764817896810,5769344221356), powerIntervalFromScaled (184683018605865939/250000000000000000:ℚ) (6433322712762,6437367442888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (35544487205049301/62500000000000000:ℚ) (4395121468578,4400272939296), powerIntervalFromScaled (623777706951315623/1000000000000000000:ℚ) (5028473590292,5033401791343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3033471917361,3049964588788), powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459)⟩,⟨powerIntervalFromScaled (45175110704743051/62500000000000000:ℚ) (6232243558078,6236444044361), powerIntervalFromScaled (770928482798815623/1000000000000000000:ℚ) (6845770764587,6849468303790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3525930802861,3542677600224), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227)⟩,⟨powerIntervalFromScaled (41794830462443051/62500000000000000:ℚ) (5564736805764,5569386352216), powerIntervalFromScaled (721682594248815623/1000000000000000000:ℚ) (6218192243222,6222403271768)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5656138864125,5670808375335)⟩,⟨powerIntervalFromScaled (253224600402123787/500000000000000000:ℚ) (3712109439319,3717354868895), powerIntervalFromScaled (612038565309473797/1000000000000000000:ℚ) (4891223462385,4896210218158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3331221196947,3347907540459), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308)⟩,⟨powerIntervalFromScaled (337297368503473787/500000000000000000:ℚ) (5636121776450,5640728516506), powerIntervalFromScaled (766202244157673797/1000000000000000000:ℚ) (6784724161762,6788475372539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3872017196610,3888752379227), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4617574501508,4633821524220)⟩,⟨powerIntervalFromScaled (305073942957873787/500000000000000000:ℚ) (4869229848627,4874225481499), powerIntervalFromScaled (712122644191373797/1000000000000000000:ℚ) (6098572884573,6102871818667)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5656138864125,5670808375335), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6503499601412,6516230664247)⟩,⟨powerIntervalFromScaled (55902808348561419/125000000000000000:ℚ) (3097029582757,3102206542798), powerIntervalFromScaled (68806393225895371/125000000000000000:ℚ) (4191075929278,4196272473016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3972648177124,3989353013308), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105)⟩,⟨powerIntervalFromScaled (78701785787836419/125000000000000000:ℚ) (5097154572956,5102051460463), powerIntervalFromScaled (89850026813407871/125000000000000000:ℚ) (6182049659761,6186287597012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4617574501508,4633821524220), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5435258634567,5450342059269)⟩,⟨powerIntervalFromScaled (69226415910786419/125000000000000000:ℚ) (4228394090763,4233583428695), powerIntervalFromScaled (81788447758607871/125000000000000000:ℚ) (5390935344135,5395683624797)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6503499601412,6516230664247), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (238670019929512769/500000000000000000:ℚ) (3405445404449,3410676516481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4676128192356,4692312469105), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (330038590382312769/500000000000000000:ℚ) (5460317278608,5465027087133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5435258634567,5450342059269), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (192823586526867907/500000000000000000:ℚ) (2495950015090,2500891018016), powerIntervalFromScaled (292082068271762769/500000000000000000:ℚ) (4570143304040,4575245333989)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821)⟩,⟨powerIntervalFromScaled (1028154223179/10000000000000:ℚ) (363867540857,365589604536), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (927505853/856582400:ℚ) (11903071750475,11912544242905)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226362053933276213/500000000000000000:ℚ) (3152680961526,3157870808774)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (685381799450215623/1000000000000000000:ℚ) (5767876216973,5772400580401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10247601230902,10248745776821), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87516188344433887/250000000000000000:ℚ) (2167688948636,2172416568092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11903071750475,11912544242905), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (598007588242115623/1000000000000000000:ℚ) (4728749208160,4733798176248)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880)⟩,⟨powerIntervalFromScaled (413650482429994803/1000000000000000000:ℚ) (2764269327900,2769338549505), powerIntervalFromScaled (653290506407296209/1000000000000000000:ℚ) (5378733434579,5383488350148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (649651937/513949440:ℚ) (16705333326744,16744521794838)⟩,⟨powerIntervalFromScaled (80119955747494803/1000000000000000000:ℚ) (253026307807,254355433428), powerIntervalFromScaled (301334388303096209/1000000000000000000:ℚ) (1742494390028,1746838073332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072), powerIntervalFromScaled (927505853/685265920:ℚ) (19404031902042,19462855363085)⟩,⟨powerIntervalFromScaled (326910422939894803/1000000000000000000:ℚ) (1962034969176,1966593370911), powerIntervalFromScaled (573167745127796209/1000000000000000000:ℚ) (4445371993779,4450510268618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880), powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174)⟩,⟨powerIntervalFromScaled (244675734374929513/500000000000000000:ℚ) (3530980165074,3536221703688), powerIntervalFromScaled (186953352694360317/250000000000000000:ℚ) (6548843256387,6552794438580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16705333326744,16744521794838), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185)⟩,⟨powerIntervalFromScaled (69985720742029513/500000000000000000:ℚ) (570299648876,572631905493), powerIntervalFromScaled (94909053819635317/250000000000000000:ℚ) (2439484494813,2444393417995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19404031902042,19462855363085), powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843)⟩,⟨powerIntervalFromScaled (204920649506929513/500000000000000000:ℚ) (2727268648328,2732322481328), powerIntervalFromScaled (168991634611085317/250000000000000000:ℚ) (5652824094596,5657420632541)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058)⟩,⟨powerIntervalFromScaled (304858026288061281/500000000000000000:ℚ) (4864210842674,4869208481519), powerIntervalFromScaled (375564242549997427/500000000000000000:ℚ) (6591173440960,6595089615326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18203636669481,18253497704185), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18979072753431,19034683180098)⟩,⟨powerIntervalFromScaled (122185391755861281/500000000000000000:ℚ) (1284161748421,1287922895302), powerIntervalFromScaled (187397748251997427/500000000000000000:ℚ) (2394307456702,2399189373579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (21144381842553,21216800935843), powerIntervalFromScaled (49157810209/34263296000:ℚ) (22045087396681,22124805363543)⟩,⟨powerIntervalFromScaled (269222650409461281/500000000000000000:ℚ) (4058590124804,4063808397326), powerIntervalFromScaled (341903857424247427/500000000000000000:ℚ) (5748590751481,5753127442846)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887)⟩,⟨powerIntervalFromScaled (647204418802182697/1000000000000000000:ℚ) (5305899769102,5310693465656), powerIntervalFromScaled (79378562822748327/100000000000000000:ℚ) (7143410707662,7146835589115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18979072753431,19034683180098), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173)⟩,⟨powerIntervalFromScaled (273834220171482697/1000000000000000000:ℚ) (1515768218915,1519848570544), powerIntervalFromScaled (40926726295608327/100000000000000000:ℚ) (2721706289439,2726757747413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (22045087396681,22124805363543), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435)⟩,⟨powerIntervalFromScaled (580435684496482697/1000000000000000000:ℚ) (4527716921168,4532831826789), powerIntervalFromScaled (73125179598228327/100000000000000000:ℚ) (6338654172249,6342773364881)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742)⟩,⟨powerIntervalFromScaled (3419042698801019/5000000000000000:ℚ) (5748600852880,5753137537812), powerIntervalFromScaled (835595217053369573/1000000000000000000:ℚ) (7697995549001,7700865831744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19772116931246,19833758056173), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912)⟩,⟨powerIntervalFromScaled (1511928802269519/5000000000000000:ℚ) (1751357197750,1755710281970), powerIntervalFromScaled (442862313370369573/1000000000000000000:ℚ) (3053146150001,3058311944110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22966245581618,23053603386435), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23907929167569,24003272888970)⟩,⟨powerIntervalFromScaled (3108993127455519/5000000000000000:ℚ) (5005251480281,5010189967589), powerIntervalFromScaled (778110668376169573/1000000000000000000:ℚ) (6938867117377,6942481317349)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639)⟩,⟨powerIntervalFromScaled (93321755468958523/125000000000000000:ℚ) (6533039750532,6537003902779), powerIntervalFromScaled (830434868588165429/1000000000000000000:ℚ) (7628845284236,7631787909579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20582831852302,20650789338912), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20994835163542,21066059301940)⟩,⟨powerIntervalFromScaled (44633928980246023/125000000000000000:ℚ) (2231175291586,2235949399146), powerIntervalFromScaled (433583888218265429/1000000000000000000:ℚ) (2960418477870,2965557704941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23907929167569,24003272888970), powerIntervalFromScaled (102953149683/68526592000:ℚ) (24386490429335,24485958469727)⟩,⟨powerIntervalFromScaled (86197645421083523/125000000000000000:ℚ) (5819425172402,5823916134049), powerIntervalFromScaled (775573804996965429/1000000000000000000:ℚ) (6905938972320,6909582853828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199)⟩,⟨powerIntervalFromScaled (191190487983465771/250000000000000000:ℚ) (6766154693454,6769922075535), powerIntervalFromScaled (850116681454626843/1000000000000000000:ℚ) (7893633485346,7896294335049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20994835163542,21066059301940), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268)⟩,⟨powerIntervalFromScaled (92802331378840771/250000000000000000:ℚ) (2361009952344,2365871187609), powerIntervalFromScaled (449140486161526843/1000000000000000000:ℚ) (3116395853832,3121577458926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102953149683/68526592000:ℚ) (24386490429335,24485958469727), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049)⟩,⟨powerIntervalFromScaled (177593713023665771/250000000000000000:ℚ) (6076782433130,6081097022722), powerIntervalFromScaled (797945242239626843/1000000000000000000:ℚ) (7198001673307,7201374607635)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368)⟩,⟨powerIntervalFromScaled (782721276053343383/1000000000000000000:ℚ) (6998837723556,7002397295060), powerIntervalFromScaled (108696808397521549/125000000000000000:ℚ) (8158174302147,8160541012142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21411279233079,21485843049268), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21832171634708,21910148684779)⟩,⟨powerIntervalFromScaled (385111966135343383/1000000000000000000:ℚ) (2490906000261,2495844212225), powerIntervalFromScaled (58058245977659049/125000000000000000:ℚ) (3272487922283,3277700793230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24870209841133,24973890610049), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25359096200285,25467078729416)⟩,⟨powerIntervalFromScaled (731005026940743383/1000000000000000000:ℚ) (6335538628237,6339660237380), powerIntervalFromScaled (102519871535621549/125000000000000000:ℚ) (7491729307351,7494812732172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946)⟩,⟨powerIntervalFromScaled (100056257536962153/125000000000000000:ℚ) (7230937803587,7234279111528), powerIntervalFromScaled (888806098627514823/1000000000000000000:ℚ) (8422310313710,8424371150607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21832171634708,21910148684779), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673)⟩,⟨powerIntervalFromScaled (49847180540674653/125000000000000000:ℚ) (2620690803693,2625696276869), powerIntervalFromScaled (479558254400214823/1000000000000000000:ℚ) (3428521180422,3433754696688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25359096200285,25467078729416), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261)⟩,⟨powerIntervalFromScaled (93933737610387153/125000000000000000:ℚ) (6595537832780,6599450375663), powerIntervalFromScaled (842213046959014823/1000000000000000000:ℚ) (7786962219637,7789738129087)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325)⟩,⟨powerIntervalFromScaled (102243298479469023/125000000000000000:ℚ) (7462307946645,7465421119931), powerIntervalFromScaled (907809491388504101/1000000000000000000:ℚ) (8685888009375,8687631865317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22257519887644,22338984254673), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22687331457396,22772357748383)⟩,⟨powerIntervalFromScaled (51525486122656523/125000000000000000:ℚ) (2750199370972,2755262824579), powerIntervalFromScaled (494415309094304101/1000000000000000000:ℚ) (3584328870513,3589572901011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25853158240714,25965532180261), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26352404633959,26469260249036)⟩,⟨powerIntervalFromScaled (96470965536031523/125000000000000000:ℚ) (6856628760666,6860316672244), powerIntervalFromScaled (864105559159604101/1000000000000000000:ℚ) (8083545129025,8085996072065)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325), powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043)⟩,⟨powerIntervalFromScaled (850192229060936613/1000000000000000000:ℚ) (7894655305601,7897315043164), powerIntervalFromScaled (902552254401531581/1000000000000000000:ℚ) (8612715418628,8614548429011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22687331457396,22772357748383), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22903913304573,22990748698066)⟩,⟨powerIntervalFromScaled (440373315511836613/1000000000000000000:ℚ) (3028183438174,3033342480318), powerIntervalFromScaled (487082295303831581/1000000000000000000:ℚ) (3507155422069,3512395477863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26352404633959,26469260249036), powerIntervalFromScaled (214253852043/137053184000:ℚ) (26603974655929,26723105149378)⟩,⟨powerIntervalFromScaled (806880633168136613/1000000000000000000:ℚ) (7315709584425,7318968511766), powerIntervalFromScaled (860317940435031581/1000000000000000000:ℚ) (8031985152893,8034493718796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210)⟩,⟨powerIntervalFromScaled (858907206948741411/1000000000000000000:ℚ) (8012807617570,8015337496041), powerIntervalFromScaled (182347251558920509/200000000000000000:ℚ) (8740668950535,8742345486012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22903913304573,22990748698066), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473)⟩,⟨powerIntervalFromScaled (447047650505441411/1000000000000000000:ℚ) (3095266342763,3100442871330), powerIntervalFromScaled (98837758224180509/200000000000000000:ℚ) (3581937098706,3587181041839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (214253852043/137053184000:ℚ) (26603974655929,26723105149378), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252)⟩,⟨powerIntervalFromScaled (817053785641041411/1000000000000000000:ℚ) (7450449041156,7453574158539), powerIntervalFromScaled (174197659379760509/200000000000000000:ℚ) (8177502484348,8179847220083)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423)⟩,⟨powerIntervalFromScaled (216890806539292983/250000000000000000:ℚ) (8130703749460,8133101578615), powerIntervalFromScaled (460430924987320529/500000000000000000:ℚ) (8868392972210,8869910654804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23121613756613,23210277099473), powerIntervalFromScaled (151368901321/102789888000:ℚ) (23340433731975,23430943935710)⟩,⟨powerIntervalFromScaled (113415352610342983/250000000000000000:ℚ) (3162193095096,3167385004276), powerIntervalFromScaled (250617575351670529/500000000000000000:ℚ) (3656572401588,3661818006068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26856843990162,26978272157252), powerIntervalFromScaled (216108863749/137053184000:ℚ) (27111013703491,27234762415364)⟩,⟨powerIntervalFromScaled (206796108449067983/250000000000000000:ℚ) (7585388988302,7588376620096), powerIntervalFromScaled (440808499334370529/500000000000000000:ℚ) (8323263302574,8325440239062)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323)⟩,⟨powerIntervalFromScaled (876160059283274201/1000000000000000000:ℚ) (8248326610423,8250590271544), powerIntervalFromScaled (185985757336212233/200000000000000000:ℚ) (8995869744395,8997226271264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (23340433731975,23430943935710), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503)⟩,⟨powerIntervalFromScaled (460214373354774201/1000000000000000000:ℚ) (3228945512157,3234150750791), powerIntervalFromScaled (101644227099812233/200000000000000000:ℚ) (3731042713217,3736287811660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (216108863749/137053184000:ℚ) (27111013703491,27234762415364), powerIntervalFromScaled (108518184801/68526592000:ℚ) (27366484859029,27492577062489)⟩,⟨powerIntervalFromScaled (837272370506374201/1000000000000000000:ℚ) (7720512001969,7723358537570), powerIntervalFromScaled (178440764619532233/200000000000000000:ℚ) (8469249716227,8471254952142)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615)⟩,⟨powerIntervalFromScaled (176939496211259523/200000000000000000:ℚ) (8365659321400,8367786766884), powerIntervalFromScaled (234734206484647793/250000000000000000:ℚ) (9123081736808,9124274879876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23560374145915,23652750186503), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23781435910514,23875696828218)⟩,⟨powerIntervalFromScaled (93341263874479523/200000000000000000:ℚ) (3295505757906,3300722329216), powerIntervalFromScaled (128786627299722793/250000000000000000:ℚ) (3805329746838,3810572230186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (27366484859029,27492577062489), powerIntervalFromScaled (43592775091/27410636800:ℚ) (27623258516202,27751717233498)⟩,⟨powerIntervalFromScaled (169463478136759523/200000000000000000:ℚ) (7855800885709,7858502779365), powerIntervalFromScaled (225687137431722793/250000000000000000:ℚ) (8615444056051,8617273757662)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090)⟩,⟨powerIntervalFromScaled (893175268298795951/1000000000000000000:ℚ) (8482685210852,8484674463817), powerIntervalFromScaled (118485716001936717/125000000000000000:ℚ) (9250011624025,9251039229608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23781435910514,23875696828218), powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887)⟩,⟨powerIntervalFromScaled (473137030673895951/1000000000000000000:ℚ) (3361856331898,3367082293207), powerIntervalFromScaled (65251379711899217/125000000000000000:ℚ) (3879415536121,3884653353354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43592775091/27410636800:ℚ) (27623258516202,27751717233498), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388)⟩,⟨powerIntervalFromScaled (857319291242695951/1000000000000000000:ℚ) (7991238664323,7993792434950), powerIntervalFromScaled (114156370030661717/125000000000000000:ℚ) (8761828868984,8763479269988)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649)⟩,⟨powerIntervalFromScaled (901593199888519909/1000000000000000000:ℚ) (8599387810664,8601236964550), powerIntervalFromScaled (239193813845750219/250000000000000000:ℚ) (9376642281540,9377502269968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (24003619934700,24099784833887), powerIntervalFromScaled (51322503023/34263296000:ℚ) (24226927124276,24325015173238)⟩,⟨powerIntervalFromScaled (479506291454219909/1000000000000000000:ℚ) (3427980058592,3433213521018), powerIntervalFromScaled (132203622260475219/250000000000000000:ℚ) (3953282425441,3958513583268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27881335730773,28012184059388), powerIntervalFromScaled (219818887161/137053184000:ℚ) (28140717554872,28273978667313)⟩,⟨powerIntervalFromScaled (867277871061519909/1000000000000000000:ℚ) (8126808577938,8129210808934), powerIntervalFromScaled (230927709612350219/250000000000000000:ℚ) (8908386912524,8909854313878)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317)⟩,⟨powerIntervalFromScaled (28435970522547643/31250000000000000:ℚ) (8715750852224,8717458070392), powerIntervalFromScaled (193121034534952781/200000000000000000:ℚ) (9502956781964,9503647147193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (24226927124276,24325015173238), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716)⟩,⟨powerIntervalFromScaled (3795420999122067/7812500000000000:ℚ) (3493860077282,3499099205428), powerIntervalFromScaled (107111326682932781/200000000000000000:ℚ) (4026913060706,4032135623244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (28140717554872,28273978667313), powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611)⟩,⟨powerIntervalFromScaled (856633721628149/976562500000000:ℚ) (8262494076368,8264741415419), powerIntervalFromScaled (186825594040832781/200000000000000000:ℚ) (9055101149347,9056381919095)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269)⟩,⟨powerIntervalFromScaled (918248621676391811/1000000000000000000:ℚ) (8831758262659,8833321777981), powerIntervalFromScaled (974375246648743821/1000000000000000000:ℚ) (9628938391394,9629457200623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24451358381938,24551388812716), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24676914607305,24778906715508)⟩,⟨powerIntervalFromScaled (492059608091691811/1000000000000000000:ℚ) (3559479832615,3564722844236), powerIntervalFromScaled (542237243072643821/1000000000000000000:ℚ) (4100290380692,4105502469137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (28401405037027,28537102180611), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28663399222184,28801555718838)⟩,⟨powerIntervalFromScaled (887064273600591811/1000000000000000000:ℚ) (8398278813731,8400367972611), powerIntervalFromScaled (944502143405643821/1000000000000000000:ℚ) (9201954742175,9203045315265)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845)⟩,⟨powerIntervalFromScaled (926485679578790937/1000000000000000000:ℚ) (8947394161221,8948812275671), powerIntervalFromScaled (61442827884348779/62500000000000000:ℚ) (9754570565927,9754915959203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24676914607305,24778906715508), powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572)⟩,⟨powerIntervalFromScaled (498243242092890937/1000000000000000000:ℚ) (3624823065656,3630068231317), powerIntervalFromScaled (34303505770142529/62500000000000000:ℚ) (4173397608880,4178597401159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28663399222184,28801555718838), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790)⟩,⟨powerIntervalFromScaled (896891703580790937/1000000000000000000:ℚ) (8534146643282,8536074397653), powerIntervalFromScaled (59677071746505029/62500000000000000:ℚ) (9348931048860,9349827926957)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576)⟩,⟨powerIntervalFromScaled (116832752145966371/125000000000000000:ℚ) (9062642855821,9063913940061), powerIntervalFromScaled (991734942072061673/1000000000000000000:ℚ) (9879836948306,9880007138126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24903596696938,25007569841572), powerIntervalFromScaled (156566116817/102789888000:ℚ) (25131405544364,25237379147654)⟩,⟨powerIntervalFromScaled (63045572724091371/125000000000000000:ℚ) (3689873805445,3695119448167), powerIntervalFromScaled (555412957479861673/1000000000000000000:ℚ) (4246218245707,4251403976122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28926701151743,29067340397790), powerIntervalFromScaled (223528910573/137053184000:ℚ) (29191311863577,29334457329535)⟩,⟨powerIntervalFromScaled (113334378409153871/125000000000000000:ℚ) (8670081612508,8671844801710), powerIntervalFromScaled (965120775667961673/1000000000000000000:ℚ) (9496013617676,9496713368977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198)⟩,⟨powerIntervalFromScaled (942777423062102219/1000000000000000000:ℚ) (9177488839701,9178611332656), powerIntervalFromScaled (500162053662316451/500000000000000000:ℚ) (10004714635594,10004721364690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (25131405544364,25237379147654), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320)⟩,⟨powerIntervalFromScaled (510423420935202219/1000000000000000000:ℚ) (3754616361037,3759860855928), powerIntervalFromScaled (280953808418416451/500000000000000000:ℚ) (4318736061248,4323906020115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (29191311863577,29334457329535), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441)⟩,⟨powerIntervalFromScaled (916414052856502219/1000000000000000000:ℚ) (8806067958406,8807663485247), powerIntervalFromScaled (487682410174466451/500000000000000000:ℚ) (9643186182816,9643685441850)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673)⟩,⟨powerIntervalFromScaled (950831687728481761/1000000000000000000:ℚ) (9291916788231,9292889196674), powerIntervalFromScaled (1008852516795749447/1000000000000000000:ℚ) (10129022529747,10129207821561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25360342040100,25468335587320), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25590407071677,25700440110973)⟩,⟨powerIntervalFromScaled (516419555074781761/1000000000000000000:ℚ) (3819035313967,3824277087852), powerIntervalFromScaled (568339850625749447/1000000000000000000:ℚ) (4390935088294,4396087621560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29457232392065,29602907622441), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29724463768113,29872692381202)⟩,⟨powerIntervalFromScaled (926108590271281761/1000000000000000000:ℚ) (8942090102988,8943514933525), powerIntervalFromScaled (985565077648649447/1000000000000000000:ℚ) (9790432660091,9790728127524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208)⟩,⟨powerIntervalFromScaled (95882460344911549/100000000000000000:ℚ) (9405911555834,9406732453955), powerIntervalFromScaled (508659973659394107/500000000000000000:ℚ) (10252915075638,10253280502744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25590407071677,25700440110973), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882)⟩,⟨powerIntervalFromScaled (52235278154511549/100000000000000000:ℚ) (3883115511132,3888353042156), powerIntervalFromScaled (287354720493094107/500000000000000000:ℚ) (4462799615768,4467933124632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29724463768113,29872692381202), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866)⟩,⟨powerIntervalFromScaled (93575845118871549/100000000000000000:ℚ) (9078132648948,9079383812270), powerIntervalFromScaled (497860672542294107/500000000000000000:ℚ) (9937737142777,9937825585209)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278)⟩,⟨powerIntervalFromScaled (966755964292117269/1000000000000000000:ℚ) (9519458173039,9520126202014), powerIntervalFromScaled (1025726177640065943/1000000000000000000:ℚ) (10376376702397,10376923766545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25821601523656,25933693665882), powerIntervalFromScaled (31832944913/20557977600:ℚ) (26053926277658,26168097196199)⟩,⟨powerIntervalFromScaled (528222899428817269/1000000000000000000:ℚ) (3946842058039,3952073875279), powerIntervalFromScaled (581016171932165943/1000000000000000000:ℚ) (4534314182499,4539427123016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29993007019184,30143812706866), powerIntervalFromScaled (45447786797/27410636800:ℚ) (30262863169320,30416269696863)⟩,⟨powerIntervalFromScaled (945363448981617269/1000000000000000000:ℚ) (9214180375546,9215254963550), powerIntervalFromScaled (1005833421998565943/1000000000000000000:ℚ) (10084962147421,10085083897671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638)⟩,⟨powerIntervalFromScaled (974625566080378687/1000000000000000000:ℚ) (9632541843621,9633055711184), powerIntervalFromScaled (1034070988386095739/1000000000000000000:ℚ) (10499392010456,10500122142991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (26053926277658,26168097196199), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988)⟩,⟨powerIntervalFromScaled (534029709527878687/1000000000000000000:ℚ) (4010200312427,4015424995481), powerIntervalFromScaled (587259829321095739/1000000000000000000:ℚ) (4605463571316,4610554453993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (30262863169320,30416269696863), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030)⟩,⟨powerIntervalFromScaled (954923398694078687/1000000000000000000:ℚ) (9350218234627,9351113401786), powerIntervalFromScaled (1015901109525295739/1000000000000000000:ℚ) (10232122316186,10232457361270)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30969230867444,31129497556346)⟩,⟨powerIntervalFromScaled (982433206362670353/1000000000000000000:ℚ) (9745147941874,9745506421875), powerIntervalFromScaled (521177081015915417/500000000000000000:ℚ) (10621945768883,10622860331163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26287382212381,26403651642988), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26521970203623,26640357944246)⟩,⟨powerIntervalFromScaled (539773014334470353/1000000000000000000:ℚ) (4073175878197,4078392056772), powerIntervalFromScaled (296720100410915417/500000000000000000:ℚ) (4676232803418,4681300192807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30534033239170,30690064445030), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30806518246015,30965198041638)⟩,⟨powerIntervalFromScaled (964438117013370353/1000000000000000000:ℚ) (9486231346818,9486944309959), powerIntervalFromScaled (512962105280515417/500000000000000000:ℚ) (10379290759358,10379842136131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30969230867444,31129497556346), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780)⟩,⟨powerIntervalFromScaled (990178684385458111/1000000000000000000:ℚ) (9857262009978,9857463941946), powerIntervalFromScaled (525287741435338249/500000000000000000:ℚ) (10744022912834,10745123196655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26521970203623,26640357944246), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921)⟩,⟨powerIntervalFromScaled (545452618003358111/1000000000000000000:ℚ) (4135754599682,4140960953170), powerIntervalFromScaled (299778537942388249/500000000000000000:ℚ) (4746607133046,4751649647324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30806518246015,30965198041638), powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420)⟩,⟨powerIntervalFromScaled (973907422242558111/1000000000000000000:ℚ) (9622204997894,9622733035955), powerIntervalFromScaled (517951264867338249/500000000000000000:ℚ) (10526452307135,10527222987369)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780), powerIntervalFromScaled (173533560217/102789888000:ℚ) (31483169967128,31648474759657)⟩,⟨powerIntervalFromScaled (997861801064493717/1000000000000000000:ℚ) (9968869755456,9968914044158), powerIntervalFromScaled (264683684246119103/250000000000000000:ℚ) (10865608541080,10866895769103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26757691124301,26878217034921), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26994545844477,27117229846941)⟩,⟨powerIntervalFromScaled (551068326323693717/1000000000000000000:ℚ) (4197922556177,4203117813227), powerIntervalFromScaled (151402561428219103/250000000000000000:ℚ) (4816572042412,4821588352956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (31080319203790,31241671573420), powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591)⟩,⟨powerIntervalFromScaled (983331134272593717/1000000000000000000:ℚ) (9758124635253,9758465089052), powerIntervalFromScaled (261458968344469103/250000000000000000:ℚ) (10673591948677,10674584839278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (31483169967128,31648474759657), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049)⟩,⟨powerIntervalFromScaled (50274117947920491/50000000000000000:ℚ) (10079842663735,10079957048749), powerIntervalFromScaled (1066831712213650117/1000000000000000000:ℚ) (10986687913624,10988163239804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26994545844477,27117229846941), powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232)⟩,⟨powerIntervalFromScaled (27830997334665491/50000000000000000:ℚ) (4259666056779,4264848994858), powerIntervalFromScaled (611599503231950117/1000000000000000000:ℚ) (4886113236863,4891102067820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (31355437123113,31519486123591), powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882)⟩,⟨powerIntervalFromScaled (49635453727845491/50000000000000000:ℚ) (9893975864570,9894126136565), powerIntervalFromScaled (1055724049496950117/1000000000000000000:ℚ) (10820694828866,10821912772099)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049), powerIntervalFromScaled (10284286123/6046464000:ℚ) (32001708705635,32172135898403)⟩,⟨powerIntervalFromScaled (25326004056028139/25000000000000000:ℚ) (10190235896005,10190509920831), powerIntervalFromScaled (1074866198129534767/1000000000000000000:ℚ) (11107246449420,11108910959439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27232535231374,27357397309232), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738)⟩,⟨powerIntervalFromScaled (14052682202280639/25000000000000000:ℚ) (4320971635447,4326141080395), powerIntervalFromScaled (617524643063034767/1000000000000000000:ℚ) (4955216640292,4960176768136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31631873011303,31798642771882), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557)⟩,⟨powerIntervalFromScaled (25051026652103139/25000000000000000:ℚ) (10029702000581,10029744446546), powerIntervalFromScaled (1065566867744934767/1000000000000000000:ℚ) (10967746245189,10969192018906)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (32001708705635,32172135898403), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558)⟩,⟨powerIntervalFromScaled (255133754169233271/250000000000000000:ℚ) (10300079994127,10300514560977), powerIntervalFromScaled (541418993003213441/500000000000000000:ℚ) (11227269724158,11229124435864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27471660149399,27598720347738), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447)⟩,⟨powerIntervalFromScaled (141882540263333271/250000000000000000:ℚ) (4381826046333,4386980871916), powerIntervalFromScaled (311692730747663441/500000000000000000:ℚ) (5023868390764,5028798643857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31909627872411,32079142594557), powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442)⟩,⟨powerIntervalFromScaled (252831733338633271/250000000000000000:ℚ) (10165178654886,10165416293804), powerIntervalFromScaled (537682069697413441/500000000000000000:ℚ) (11114731644742,11116407962611)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32524853606678,32700487965763)⟩,⟨powerIntervalFromScaled (513983364797215417/500000000000000000:ℚ) (10409361366905,10409957314554), powerIntervalFromScaled (1090746868794175177/1000000000000000000:ℚ) (11346743468134,11348789331977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27711921460163,27841199885447), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410)⟩,⟨powerIntervalFromScaled (286444188823215417/500000000000000000:ℚ) (4442216259324,4447355386773), powerIntervalFromScaled (629181756458875177/1000000000000000000:ℚ) (5092054836345,5096954094483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (32188702707238,32360986664442), powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951)⟩,⟨powerIntervalFromScaled (510283251176965417/500000000000000000:ℚ) (10300542221931,10300977467897), powerIntervalFromScaled (1085115677312975177/1000000000000000000:ℚ) (11261636621346,11263546133083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32524853606678,32700487965763), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690)⟩,⟨powerIntervalFromScaled (517667554931275261/500000000000000000:ℚ) (10518066576680,10518824680923), powerIntervalFromScaled (1098592641091626619/1000000000000000000:ℚ) (11465653564188,11467891463668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27953320022500,28084836842410), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760)⟩,⟨powerIntervalFromScaled (289090875722375261/500000000000000000:ℚ) (4502129455809,4507251853358), powerIntervalFromScaled (634913327498626619/1000000000000000000:ℚ) (5159762531129,5164629725086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (32469098513361,32644176050951), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107)⟩,⟨powerIntervalFromScaled (514879800265425261/500000000000000000:ℚ) (10435778969976,10436414176436), powerIntervalFromScaled (1094821295933326619/1000000000000000000:ℚ) (11408446912762,11410592204367)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690), powerIntervalFromScaled (177431471839/102789888000:ℚ) (33052611154816,33233537913459)⟩,⟨powerIntervalFromScaled (8145624748952103/7812500000000000:ℚ) (10626182337293,10627103311406), powerIntervalFromScaled (221275019824231943/200000000000000000:ℚ) (11583986045734,11586416797840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28195856692490,28329632135760), powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736)⟩,⟨powerIntervalFromScaled (4557891386764603/7812500000000000:ℚ) (4561553024645,4566657707063), powerIntervalFromScaled (128115995149771943/200000000000000000:ℚ) (5226978231449,5231812342514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32750816285155,32928711820107), powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567)⟩,⟨powerIntervalFromScaled (32465814274136537/31250000000000000:ℚ) (10570875310306,10571712770309), powerIntervalFromScaled (220896162246391943/200000000000000000:ℚ) (11555148398018,11557531992011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (33052611154816,33233537913459), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (524940557740687231/500000000000000000:ℚ) (10733695512123,10734780007325), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28439532323474,28575586679736), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (294286616173587231/500000000000000000:ℚ) (4620474558309,4625560586424), powerIntervalFromScaled (646181503908583797/1000000000000000000:ℚ) (5293688892267,5298488951778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (33033857013819,33214595034567), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (524002850690837231/500000000000000000:ℚ) (10705817794569,10706859741019), powerIntervalFromScaled (1114094040702983797/1000000000000000000:ℚ) (11701727094831,11704351450494)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T13Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T13Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T13Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T13Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T13Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T13Pack4Fast.wy smallRowParametersB9T13Pack4Fast.wz smallRowParametersB9T13Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5911418273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5062090273129/8000000000000:ℚ)):ℝ)*|v|^p+(((8919/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5977917273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5570565273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-4769/125000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T12Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T13Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
