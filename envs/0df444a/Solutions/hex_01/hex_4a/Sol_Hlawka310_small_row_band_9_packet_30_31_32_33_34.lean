-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_30_31_32_33_34
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:12:02.353917+00:00
-- url     : https://prove2.me/submissions/ed224f77-8517-4334-9d27-7e83f7f2fb3f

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

def smallRowParametersB9T30Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7857030273129/8000000000000:ℚ),(4905878273129/8000000000000:ℚ),(-45763/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (379754819/3212184000:ℚ) (91189814884,93157817494)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (978588104797096209/1000000000000000000:ℚ) (9689640493492,9690075802137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (91189814884,93157817494), powerIntervalFromScaled (3002232961/12848736000:ℚ) (408211055288,414189344908)⟩,⟨powerIntervalFromScaled (209784047260316113/250000000000000000:ℚ) (7745558678944,7748378689079), powerIntervalFromScaled (123529597523290071/125000000000000000:ℚ) (9829115631295,9829357036239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (1776981197/6424368000:ℚ) (591664250001,599317286574)⟩,⟨powerIntervalFromScaled (205155848718666113/250000000000000000:ℚ) (7497909472465,7500986627486), powerIntervalFromScaled (121951812068802571/125000000000000000:ℚ) (9646782041046,9647276361265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486), powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865)⟩,⟨powerIntervalFromScaled (195338531311391113/250000000000000000:ℚ) (6981038195045,6984614057134), powerIntervalFromScaled (119611353108415071/125000000000000000:ℚ) (9378292111300,9379149899767)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (408211055288,414189344908), powerIntervalFromScaled (4497381843/17131648000:ℚ) (527416076221,534517289220)⟩,⟨powerIntervalFromScaled (942619386622578621/1000000000000000000:ℚ) (9175248046003,9176373457813), powerIntervalFromScaled (979241287456462577/1000000000000000000:ℚ) (9699062754189,9699485053162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (591664250001,599317286574), powerIntervalFromScaled (310303069/1027898880:ℚ) (717197045399,725838724967)⟩,⟨powerIntervalFromScaled (923487243047878621/1000000000000000000:ℚ) (8905246053351,8906717412721), powerIntervalFromScaled (960895967985162577/1000000000000000000:ℚ) (9435524316276,9436305533454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476)⟩,⟨powerIntervalFromScaled (877969840196978621/1000000000000000000:ℚ) (8273155634856,8275390668122), powerIntervalFromScaled (921902534395262577/1000000000000000000:ℚ) (8882995501561,8884494855231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (4497381843/17131648000:ℚ) (527416076221,534517289220), powerIntervalFromScaled (7487679607/25697472000:ℚ) (663445225655,671677042462)⟩,⟨powerIntervalFromScaled (95173923922171873/100000000000000000:ℚ) (9304838323672,9305793657670), powerIntervalFromScaled (98767943709453903/100000000000000000:ℚ) (9821042041284,9821294747619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (717197045399,725838724967), powerIntervalFromScaled (1401204777/4282912000:ℚ) (856007180747,865624985079)⟩,⟨powerIntervalFromScaled (93234444496001873/100000000000000000:ℚ) (9029928823914,9031241856712), powerIntervalFromScaled (96870134017673903/100000000000000000:ℚ) (9547373638420,9548003788436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104)⟩,⟨powerIntervalFromScaled (88010222495751873/100000000000000000:ℚ) (8302440577972,8304641709422), powerIntervalFromScaled (92346617565453903/100000000000000000:ℚ) (8904950136202,8906421868397)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (663445225655,671677042462), powerIntervalFromScaled (10477977371/34263296000:ℚ) (737880952495,746675354000)⟩,⟨powerIntervalFromScaled (241183128351544511/250000000000000000:ℚ) (9490449561337,9491156829158), powerIntervalFromScaled (983389089414879907/1000000000000000000:ℚ) (9758962378545,9759301667773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (856007180747,865624985079), powerIntervalFromScaled (17464109261/51394944000:ℚ) (930459112938,940556812320)⟩,⟨powerIntervalFromScaled (236336091893544511/250000000000000000:ℚ) (9213909473133,9214984415593), powerIntervalFromScaled (964132893905679907/1000000000000000000:ℚ) (9481858624083,9482577488338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1485475114827,1498406433445)⟩,⟨powerIntervalFromScaled (222389851365419511/250000000000000000:ℚ) (8432710154847,8434758704887), powerIntervalFromScaled (912174847227279907/1000000000000000000:ℚ) (8746794257652,8748463235292)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (10477977371/34263296000:ℚ) (737880952495,746675354000), powerIntervalFromScaled (968151347/3023232000:ℚ) (816653658692,826005985391)⟩,⟨powerIntervalFromScaled (483090252272854619/500000000000000000:ℚ) (9511205438863,9511884643817), powerIntervalFromScaled (246172002120865939/250000000000000000:ℚ) (9777744205564,9778057358783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17464109261/51394944000:ℚ) (930459112938,940556812320), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1008310128379,1018880492358)⟩,⟨powerIntervalFromScaled (473446526924504619/500000000000000000:ℚ) (9235904590090,9236950716624), powerIntervalFromScaled (241357548109790939/250000000000000000:ℚ) (9500448497624,9501142254494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1485475114827,1498406433445), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423)⟩,⟨powerIntervalFromScaled (443722154821254619/500000000000000000:ℚ) (8403520234544,8405603224557), powerIntervalFromScaled (227482148062565939/250000000000000000:ℚ) (8715437431944,8717145035394)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (816653658692,826005985391), powerIntervalFromScaled (34400359483/102789888000:ℚ) (899803532568,909707065852)⟩,⟨powerIntervalFromScaled (60413863671036801/62500000000000000:ℚ) (9517534175698,9518204811090), powerIntervalFromScaled (24624732193905857/25000000000000000:ℚ) (9782102195067,9782409276548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1008310128379,1018880492358), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1089585152098,1100619649330)⟩,⟨powerIntervalFromScaled (59220660024299301/62500000000000000:ℚ) (9244963510894,9245997747603), powerIntervalFromScaled (24145591019688357/25000000000000000:ℚ) (9506088742116,9506774871063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1719147005551,1732961303085)⟩,⟨powerIntervalFromScaled (55268524688330551/62500000000000000:ℚ) (8360135437484,8362269348634), powerIntervalFromScaled (22666405181818357/25000000000000000:ℚ) (8669819471073,8671582980562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (34400359483/102789888000:ℚ) (899803532568,909707065852), powerIntervalFromScaled (747574441/2141456000:ℚ) (987369338049,997815356592)⟩,⟨powerIntervalFromScaled (1509466568584203/1562500000000000:ℚ) (9509457535662,9510139106346), powerIntervalFromScaled (984295321278115623/1000000000000000000:ℚ) (9772064918837,9772385980535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1089585152098,1100619649330), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490)⟩,⟨powerIntervalFromScaled (2960188801575281/3125000000000000:ℚ) (9241124446358,9242163723378), powerIntervalFromScaled (965317159325115623/1000000000000000000:ℚ) (9498828315326,9499524262466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1719147005551,1732961303085), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435)⟩,⟨powerIntervalFromScaled (5500741266934937/6250000000000000:ℚ) (8302665626078,8304866496431), powerIntervalFromScaled (902360973979815623/1000000000000000000:ℚ) (8610056752420,8611892985545)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (987369338049,997815356592), powerIntervalFromScaled (37366786853/102789888000:ℚ) (1079388523490,1090366355889)⟩,⟨powerIntervalFromScaled (482246701374423787/500000000000000000:ℚ) (9487023455346,9487735349206), powerIntervalFromScaled (982608955116337787/1000000000000000000:ℚ) (9747687405299,9748042359611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1262503440544,1274435548074)⟩,⟨powerIntervalFromScaled (473043241765173787/500000000000000000:ℚ) (9224447275703,9225508421841), powerIntervalFromScaled (963915048555937787/1000000000000000000:ℚ) (9478738089270,9479461163022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435), powerIntervalFromScaled (16379004919/34263296000:ℚ) (1971552859397,1986158218590)⟩,⟨powerIntervalFromScaled (437457108239373787/500000000000000000:ℚ) (8231248053773,8233531344734), powerIntervalFromScaled (897046565734437787/1000000000000000000:ℚ) (8536293134307,8538218313917)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (37366786853/102789888000:ℚ) (1079388523490,1090366355889), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1175897318091,1187394392139)⟩,⟨powerIntervalFromScaled (961929172907314749/1000000000000000000:ℚ) (9450306183041,9451067543085), powerIntervalFromScaled (244983378075710907/250000000000000000:ℚ) (9709051337175,9709459830312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1262503440544,1274435548074), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1354193197594,1366556317284)⟩,⟨powerIntervalFromScaled (944012980392814749/1000000000000000000:ℚ) (9195013679526,9196113317811), powerIntervalFromScaled (240405505149360907/250000000000000000:ℚ) (9445911055586,9446678323238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (1971552859397,1986158218590), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029)⟩,⟨powerIntervalFromScaled (868686887918314749/1000000000000000000:ℚ) (8146047712610,8148428176091), powerIntervalFromScaled (222679269678035907/250000000000000000:ℚ) (8448700350345,8450729973222)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1175897318091,1187394392139), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1382523061799,1395013527817)⟩,⟨powerIntervalFromScaled (118470153891054791/125000000000000000:ℚ) (9248242010898,9249271941465), powerIntervalFromScaled (981734632043273797/1000000000000000000:ℚ) (9735056015626,9735428497541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1354193197594,1366556317284), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608)⟩,⟨powerIntervalFromScaled (116391206856167291/125000000000000000:ℚ) (9012796096155,9014131030655), powerIntervalFromScaled (963905044092973797/1000000000000000000:ℚ) (9478594787656,9479318054682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141)⟩,⟨powerIntervalFromScaled (105890446887004791/125000000000000000:ℚ) (7853183565034,7855888288600), powerIntervalFromScaled (888838876464573797/1000000000000000000:ℚ) (8422762747184,8424823049935)⟩⟩])

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1382523061799,1395013527817), powerIntervalFromScaled (7463809213/17131648000:ℚ) (1607515065243,1620926930678)⟩,⟨powerIntervalFromScaled (117094105018173919/125000000000000000:ℚ) (9092187976158,9093421030833), powerIntervalFromScaled (970444684275139909/1000000000000000000:ℚ) (9572411777789,9573007854321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1756338253846,1770279172340)⟩,⟨powerIntervalFromScaled (115227201997398919/125000000000000000:ℚ) (8881803673098,8883304524018), powerIntervalFromScaled (953882419443439909/1000000000000000000:ℚ) (9335374823066,9336289704890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2686043037809,2702140383483)⟩,⟨powerIntervalFromScaled (103578936858111419/125000000000000000:ℚ) (7604725685661,7607693334627), powerIntervalFromScaled (870117132132239909/1000000000000000000:ℚ) (8165591270209,8167949555532)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/17131648000:ℚ) (1607515065243,1620926930678), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1851126972379,1865374537382)⟩,⟨powerIntervalFromScaled (460901838586918773/500000000000000000:ℚ) (8881608047002,8883109143658), powerIntervalFromScaled (119414190711920371/125000000000000000:ℚ) (9355782992772,9356670760308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1756338253846,1770279172340), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318)⟩,⟨powerIntervalFromScaled (454492497490118773/500000000000000000:ℚ) (8702275723468,8703999491903), powerIntervalFromScaled (117553900854382871/125000000000000000:ℚ) (9144239551275,9145405274668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2686043037809,2702140383483), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333)⟩,⟨powerIntervalFromScaled (403057288639368773/500000000000000000:ℚ) (7305594720946,7308863551626), powerIntervalFromScaled (105932591054845371/125000000000000000:ℚ) (7857736720479,7860436520265)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1851126972379,1865374537382), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (471288651381162769/500000000000000000:ℚ) (9174651369196,9175777558105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (464898241047662769/500000000000000000:ℚ) (8994005508678,8995364410920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (413555128638212769/500000000000000000:ℚ) (7584398202821,7587386856619)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (306420629/377904000:ℚ) (6304640449383,6317873979072)⟩,⟨powerIntervalFromScaled (77484781577/156250000000:ℚ) (3600045414459,3605289962540), powerIntervalFromScaled (440104187760476213/500000000000000000:ℚ) (8303899236004,8306098674985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622)⟩,⟨powerIntervalFromScaled (2718637372189/5000000000000:ℚ) (4116715094962,4121924581449), powerIntervalFromScaled (440104187760476213/500000000000000000:ℚ) (8303899236004,8306098674985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080)⟩,⟨powerIntervalFromScaled (70986661273/250000000000:ℚ) (1597986674693,1602167758863), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6304640449383,6317873979072), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (87026612879184377/1000000000000000000:ℚ) (285413787561,286863804577), powerIntervalFromScaled (186090207882408887/250000000000000000:ℚ) (6504848272662,6508835426630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (214818734515484377/1000000000000000000:ℚ) (1064344621268,1067747559421), powerIntervalFromScaled (198073736994158887/250000000000000000:ℚ) (7123878688285,7127322011799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132933967412958887/250000000000000000:ℚ) (3985134379523,3990362056789)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13766550078073,13786658673567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (218465612776320487/500000000000000000:ℚ) (2993768011565,2998917263526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549)⟩,⟨powerIntervalFromScaled (175108133525803791/1000000000000000000:ℚ) (790285639113,793148752881), powerIntervalFromScaled (282213805341420487/500000000000000000:ℚ) (4346977179006,4352140524909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16926702331689,16967430004628)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323625209282096209/1000000000000000000:ℚ) (1933380737487,1937913191368)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13766550078073,13786658673567), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87904795757884229/250000000000000000:ℚ) (2181723738890,2186461860970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549), powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227)⟩,⟨powerIntervalFromScaled (35673801441552573/500000000000000000:ℚ) (213701873674,214876142271), powerIntervalFromScaled (132811980401309229/250000000000000000:ℚ) (3979808686238,3985036970790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16926702331689,16967430004628), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (262744310972847427/500000000000000000:ℚ) (3917118032014,3922352698218)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847), powerIntervalFromScaled (34185525937/25697472000:ℚ) (18683342822960,18736743066952)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147964481485658589/1000000000000000000:ℚ) (618349408787,620806605939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680)⟩,⟨powerIntervalFromScaled (16140027423578451/125000000000000000:ℚ) (507055571489,509214468548), powerIntervalFromScaled (388511021081258589/1000000000000000000:ℚ) (2522994392267,2527950112307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22386621214426,22469151484864)⟩,⟨powerIntervalFromScaled (204107273316341411/1000000000000000000:ℚ) (987928165658,991192005387), powerIntervalFromScaled (65045780978721549/125000000000000000:ℚ) (3861623285327,3866862408558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (34185525937/25697472000:ℚ) (18683342822960,18736743066952), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20504549067520,20571890141237)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (107664885628020529/500000000000000000:ℚ) (1068034775538,1071444227846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880)⟩,⟨powerIntervalFromScaled (48642291989829471/500000000000000000:ℚ) (335709532038,337337046254), powerIntervalFromScaled (375416955899309063/1000000000000000000:ℚ) (2400092534587,2404977977091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22386621214426,22469151484864), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683)⟩,⟨powerIntervalFromScaled (269213902804990937/1000000000000000000:ℚ) (1478658978664,1482691800697), powerIntervalFromScaled (303637993350320529/500000000000000000:ℚ) (4835881558515,4840890381338)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20504549067520,20571890141237), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22418153528012,22500944661296)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (281769508844061673/1000000000000000000:ℚ) (1580170822256,1584330601933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909)⟩,⟨powerIntervalFromScaled (69505152994638327/1000000000000000000:ℚ) (205711061195,206852653417), powerIntervalFromScaled (366577232903141889/1000000000000000000:ℚ) (2318218120686,2323051792751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338)⟩,⟨powerIntervalFromScaled (332439390016958111/1000000000000000000:ℚ) (2010556802871,2015157787072), powerIntervalFromScaled (692571197948261673/1000000000000000000:ℚ) (5856216618777,5860683342965)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22418153528012,22500944661296), powerIntervalFromScaled (25262373433/17131648000:ℚ) (23409830434492,23500928330076)⟩,⟨powerIntervalFromScaled (15544874728658271/250000000000000000:ℚ) (174904586727,175915879601), powerIntervalFromScaled (60995023506594103/250000000000000000:ℚ) (1281172306355,1284928964723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333)⟩,⟨powerIntervalFromScaled (31872738186980897/250000000000000000:ℚ) (497762822559,499895329015), powerIntervalFromScaled (71585617308816729/250000000000000000:ℚ) (1617664289756,1621868575540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27575750815487,27703770853230)⟩,⟨powerIntervalFromScaled (117362419733733271/250000000000000000:ℚ) (3323760381444,3328981181910), powerIntervalFromScaled (166066086585444103/250000000000000000:ℚ) (5510843598339,5515524599137)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/17131648000:ℚ) (23409830434492,23500928330076), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (42801521724487231/500000000000000000:ℚ) (278638647909,280063831555), powerIntervalFromScaled (273165583571275177/1000000000000000000:ℚ) (1510380071037,1514453602714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (119082910660324823/1000000000000000000:ℚ) (450674395377,452669262267), powerIntervalFromScaled (141443017497062769/500000000000000000:ℚ) (1589299711846,1593470443597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27575750815487,27703770853230), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (251097540774237231/500000000000000000:ℚ) (3666777306399,3672022968341), powerIntervalFromScaled (702968210788075177/1000000000000000000:ℚ) (5984712680764,5989092185536)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T30Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T30Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (49037531/100380750:ℚ) (2067911511600,2082778899645)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54191120964221549/125000000000000000:ℚ) (2959872281893,2965011340337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (120138137/321218400:ℚ) (1149045040584,1160401409980)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2067911511600,2082778899645), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (39778834652415771/250000000000000000:ℚ) (687380172087,690007620366), powerIntervalFromScaled (675471057659296209/1000000000000000000:ℚ) (5646789599160,5651389831215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1149045040584,1160401409980), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (72325813919390771/250000000000000000:ℚ) (1642086132036,1646318738855), powerIntervalFromScaled (767357704760896209/1000000000000000000:ℚ) (6799632867671,6803371042758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (57013873691640771/250000000000000000:ℚ) (1161203583334,1164771635894), powerIntervalFromScaled (747115866101396209/1000000000000000000:ℚ) (6539947202007,6543905691946)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4140150871398,4156779648993)⟩,⟨powerIntervalFromScaled (116219289658191113/250000000000000000:ℚ) (3276708791364,3281922358089), powerIntervalFromScaled (144605426766387687/250000000000000000:ℚ) (4504851356273,4509972966684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (713423611/1284873600:ℚ) (2740763484541,2756936027639)⟩,⟨powerIntervalFromScaled (151215380192041113/250000000000000000:ℚ) (4807900605139,4812920242388), powerIntervalFromScaled (177122041428987687/250000000000000000:ℚ) (6053287790631,6057619135444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077)⟩,⟨powerIntervalFromScaled (132488360656091113/250000000000000000:ℚ) (3965690960437,3970920805659), powerIntervalFromScaled (161832432113712687/250000000000000000:ℚ) (5307396238565,5312189152570)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4140150871398,4156779648993), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4390637604396,4407095557339)⟩,⟨powerIntervalFromScaled (100501585332058619/200000000000000000:ℚ) (3670105049401,3675350721325), powerIntervalFromScaled (558244803693496449/1000000000000000000:ℚ) (4277790626202,4282969705194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2740763484541,2756936027639), powerIntervalFromScaled (2455702391/4282912000:ℚ) (2941443293458,2957849784742)⟩,⟨powerIntervalFromScaled (129486500783998619/200000000000000000:ℚ) (5308623699618,5313415971298), powerIntervalFromScaled (698183542379196449/1000000000000000000:ℚ) (5925470669738,5929890879526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091)⟩,⟨powerIntervalFromScaled (113032555117018619/200000000000000000:ℚ) (4355226905323,4360388270059), powerIntervalFromScaled (623332133581296449/1000000000000000000:ℚ) (5023242390860,5028172922430)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4390637604396,4407095557339), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4649170941872,4665384522001)⟩,⟨powerIntervalFromScaled (504315020218140109/1000000000000000000:ℚ) (3689345665699,3694591311166), powerIntervalFromScaled (69786500154390071/125000000000000000:ℚ) (4278317454584,4283496419766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (2941443293458,2957849784742), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (654206926771340109/1000000000000000000:ℚ) (5389727390899,5394476330154), powerIntervalFromScaled (87901429041115071/125000000000000000:ℚ) (5987729091834,5992106501627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770)⟩,⟨powerIntervalFromScaled (564217633341240109/1000000000000000000:ℚ) (4344621797722,4349785705176), powerIntervalFromScaled (77622063665690071/125000000000000000:ℚ) (4995614859860,5000557570708)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4649170941872,4665384522001), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4915792849570,4931686040944)⟩,⟨powerIntervalFromScaled (502902511450178621/1000000000000000000:ℚ) (3674303609052,3679549287437), powerIntervalFromScaled (555145298798062577/1000000000000000000:ℚ) (4243237901548,4248424242603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3366127820522,3382828723990)⟩,⟨powerIntervalFromScaled (657788243145578621/1000000000000000000:ℚ) (5432758529726,5437483770721), powerIntervalFromScaled (705074200712962577/1000000000000000000:ℚ) (6010846763702,6015208045893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265)⟩,⟨powerIntervalFromScaled (559718881318078621/1000000000000000000:ℚ) (4294254171971,4299429650713), powerIntervalFromScaled (615093930041662577/1000000000000000000:ℚ) (4926831054414,4931803139835)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4915792849570,4931686040944), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5052149897149,5067853628034)⟩,⟨powerIntervalFromScaled (51212158066451873/100000000000000000:ℚ) (3772825509562,3778069393813), powerIntervalFromScaled (134738309149552863/250000000000000000:ℚ) (4064168175884,4069385656419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3366127820522,3382828723990), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3477193312503,3493929673522)⟩,⟨powerIntervalFromScaled (66951397611571873/100000000000000000:ℚ) (5574396322513,5579040152505), powerIntervalFromScaled (173479934875752863/250000000000000000:ℚ) (5872833769727,5877289438848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689)⟩,⟨powerIntervalFromScaled (56726860319901873/100000000000000000:ℚ) (4378884776853,4384040336856), powerIntervalFromScaled (148957383481852863/250000000000000000:ℚ) (4703682729162,4708740594080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5052149897149,5067853628034), powerIntervalFromScaled (190739977/256974720:ℚ) (5190544439879,5206038799017)⟩,⟨powerIntervalFromScaled (254419950986256591/500000000000000000:ℚ) (3737661395274,3742906345631), powerIntervalFromScaled (53520605500173903/100000000000000000:ℚ) (4023073923176,4028296981582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3477193312503,3493929673522), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099)⟩,⟨powerIntervalFromScaled (334372683532156591/500000000000000000:ℚ) (5565077170639,5569726516070), powerIntervalFromScaled (69270171346633903/100000000000000000:ℚ) (5857824226599,5862289884207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280)⟩,⟨powerIntervalFromScaled (281116460223106591/500000000000000000:ℚ) (4322378435668,4327547556374), powerIntervalFromScaled (59041898144123903/100000000000000000:ℚ) (4641595630696,4646674710658)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5190544439879,5206038799017), powerIntervalFromScaled (6435622921/8565824000:ℚ) (5330981489718,5346246268435)⟩,⟨powerIntervalFromScaled (126193855490669511/250000000000000000:ℚ) (3694252726837,3699498342644), powerIntervalFromScaled (530679167992479907/1000000000000000000:ℚ) (3973603861764,3978832841043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3705238403017,3721997552540)⟩,⟨powerIntervalFromScaled (166800073388044511/250000000000000000:ℚ) (5546358419186,5551018775919), powerIntervalFromScaled (690710785850179907/1000000000000000000:ℚ) (5833316282141,5837798131414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192)⟩,⟨powerIntervalFromScaled (139082351871744511/250000000000000000:ℚ) (4256427762308,4261611378329), powerIntervalFromScaled (584143383479379907/1000000000000000000:ℚ) (4569906809999,4575008913280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (6435622921/8565824000:ℚ) (5330981489718,5346246268435), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5473466009906,5488480704433)⟩,⟨powerIntervalFromScaled (249966516320754619/500000000000000000:ℚ) (3642744005621,3647989467461), powerIntervalFromScaled (131344488690290939/250000000000000000:ℚ) (3915916465304,3921151239933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3705238403017,3721997552540), powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827)⟩,⟨powerIntervalFromScaled (332441790101054619/500000000000000000:ℚ) (5518328236575,5523004913738), powerIntervalFromScaled (171988065857815939/250000000000000000:ℚ) (5799412674823,5803916681349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258)⟩,⟨powerIntervalFromScaled (274781294979504619/500000000000000000:ℚ) (4181224983859,4186423350925), powerIntervalFromScaled (144251931012790939/250000000000000000:ℚ) (4488819490027,4493945702861)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5473466009906,5488480704433), powerIntervalFromScaled (19772610889/25697472000:ℚ) (5618002916020,5632746729768)⟩,⟨powerIntervalFromScaled (30894865771561801/62500000000000000:ℚ) (3583299776896,3588543770083), powerIntervalFromScaled (12982701315870857/25000000000000000:ℚ) (3850189991047,3855429891902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827), powerIntervalFromScaled (5610017971/8565824000:ℚ) (3941206881908,3957922457712)⟩,⟨powerIntervalFromScaled (41362517471911801/62500000000000000:ℚ) (5481092159446,5485790203365), powerIntervalFromScaled (17110792820948357/25000000000000000:ℚ) (5756233465536,5760765282417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5140981709726,5156552998834)⟩,⟨powerIntervalFromScaled (33871076589899301/62500000000000000:ℚ) (4096986200290,4102198800861), powerIntervalFromScaled (14225431284468357/25000000000000000:ℚ) (4398560429664,4403711023288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (19772610889/25697472000:ℚ) (5618002916020,5632746729768), powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782)⟩,⟨powerIntervalFromScaled (1524797647734031/3125000000000000:ℚ) (3516104892906,3521345532664), powerIntervalFromScaled (512475382932915623/1000000000000000000:ℚ) (3776622760614,3781866501725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (3941206881908,3957922457712), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268)⟩,⟨powerIntervalFromScaled (257013942783707/390625000000000:ℚ) (5434773145556,5439497265130), powerIntervalFromScaled (680154986344115623/1000000000000000000:ℚ) (5703916131754,5708481026252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5140981709726,5156552998834), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (1667057265006531/3125000000000000:ℚ) (4003951899540,4009177349930), powerIntervalFromScaled (560177503562315623/1000000000000000000:ℚ) (4299380432772,4304554772127)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579)⟩ ![
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782), powerIntervalFromScaled (4047670603/5139494400:ℚ) (5913253316072,5927391818345)⟩,⟨powerIntervalFromScaled (240395428251623787/500000000000000000:ℚ) (3441364864061,3446599622519), powerIntervalFromScaled (504886181222537787/1000000000000000000:ℚ) (3695433527995,3700679135278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4185143350288,4201746399370)⟩,⟨powerIntervalFromScaled (326677699200373787/500000000000000000:ℚ) (5379511688302,5384266181865), powerIntervalFromScaled (675128252064037787/1000000000000000000:ℚ) (5642615728355,5647218510138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5478983944463,5493988612731)⟩,⟨powerIntervalFromScaled (262065588532323787/500000000000000000:ℚ) (3902387589868,3907623549003), powerIntervalFromScaled (550494338653137787/1000000000000000000:ℚ) (4191554970535,4196751424765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (4047670603/5139494400:ℚ) (5913253316072,5927391818345), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6063976411831,6077779908767)⟩,⟨powerIntervalFromScaled (472890621244514749/1000000000000000000:ℚ) (3359306306806,3364531941953), powerIntervalFromScaled (124136758261160907/250000000000000000:ℚ) (3606861944517,3612106686658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4185143350288,4201746399370), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130)⟩,⟨powerIntervalFromScaled (648005274008214749/1000000000000000000:ℚ) (5315465998439,5320254682169), powerIntervalFromScaled (167339507405760907/250000000000000000:ℚ) (5572505123302,5577150074375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5478983944463,5493988612731), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5652395479864,5667072336291)⟩,⟨powerIntervalFromScaled (513961378492114749/1000000000000000000:ℚ) (3792584563473,3797827643462), powerIntervalFromScaled (134993492551385907/250000000000000000:ℚ) (4075384931385,4080600786330)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6063976411831,6077779908767), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6371642069541,6384709435896)⟩,⟨powerIntervalFromScaled (56098955040067291/125000000000000000:ℚ) (3112870737119,3118051509504), powerIntervalFromScaled (492926722669273797/1000000000000000000:ℚ) (3568620260272,3573863675324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443)⟩,⟨powerIntervalFromScaled (78628040220729791/125000000000000000:ℚ) (5090199002254,5095099121279), powerIntervalFromScaled (668313038858173797/1000000000000000000:ℚ) (5559837470533,5564489907266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5652395479864,5667072336291), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716)⟩,⟨powerIntervalFromScaled (60632687092317291/125000000000000000:ℚ) (3485981057399,3491219601803), powerIntervalFromScaled (534084815865973797/1000000000000000000:ℚ) (4010803092657,4016027700953)⟩⟩])

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6371642069541,6384709435896), powerIntervalFromScaled (713423611/856582400:ℚ) (6687631418660,6699872624288)⟩,⟨powerIntervalFromScaled (53607283848048919/125000000000000000:ℚ) (2913537039470,2918661267057), powerIntervalFromScaled (471532783500939909/1000000000000000000:ℚ) (3345265295112,3350489084875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4830128480700,4846131945817)⟩,⟨powerIntervalFromScaled (76779042328936419/125000000000000000:ℚ) (4916781768319,4921758031293), powerIntervalFromScaled (652088669908039909/1000000000000000000:ℚ) (5364326117229,5369088816158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716), powerIntervalFromScaled (492774913/604646400:ℚ) (6375638149434,6388695504270)⟩,⟨powerIntervalFromScaled (57496997848273919/125000000000000000:ℚ) (3226509469964,3231714256983), powerIntervalFromScaled (507888877060439909/1000000000000000000:ℚ) (3727490203696,3732735374724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (713423611/856582400:ℚ) (6687631418660,6699872624288), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7011981168430,7023303966756)⟩,⟨powerIntervalFromScaled (203005367118218773/500000000000000000:ℚ) (2690218301906,2695256008589), powerIntervalFromScaled (55912736294207871/125000000000000000:ℚ) (3097830772342,3103007927966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4830128480700,4846131945817), powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589)⟩,⟨powerIntervalFromScaled (298274550776568773/500000000000000000:ℚ) (4711959365638,4717014313925), powerIntervalFromScaled (79131523018707871/125000000000000000:ℚ) (5137745905464,5142623665432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (492774913/604646400:ℚ) (6375638149434,6388695504270), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564)⟩,⟨powerIntervalFromScaled (215811233927818773/500000000000000000:ℚ) (2940931339390,2946064461131), powerIntervalFromScaled (59812652159532871/125000000000000000:ℚ) (3417518878006,3422751275655)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7011981168430,7023303966756), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (213245941578612769/500000000000000000:ℚ) (2890149141293,2895265485097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (308730477243862769/500000000000000000:ℚ) (4954472240525,4959432684914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (226088460585012769/500000000000000000:ℚ) (3147132039589,3152320665123)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (429021187/401523000:ℚ) (11561191757257,11568852599727)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101)⟩,⟨powerIntervalFromScaled (2257283386899/10000000000000:ℚ) (1143983904671,1147523474699), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11561191757257,11568852599727), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13348720247956,13366337265974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (155529401132315623/1000000000000000000:ℚ) (664931812488,667505033690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019)⟩,⟨powerIntervalFromScaled (121936461063184377/1000000000000000000:ℚ) (466490696336,468532543962), powerIntervalFromScaled (357772088108821379/1000000000000000000:ℚ) (2237555349428,2242333985137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561), powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268702699484615623/1000000000000000000:ℚ) (1474570870403,1478598375722)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13348720247956,13366337265974), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14295043060772,14318386371162)⟩,⟨powerIntervalFromScaled (4541901437958619/200000000000000000:ℚ) (40329015756,40647084111), powerIntervalFromScaled (21726799848865071/125000000000000000:ℚ) (781795097310,784639527523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929)⟩,⟨powerIntervalFromScaled (14352877441547429/125000000000000000:ℚ) (427384182097,429308415076), powerIntervalFromScaled (50654273179501381/200000000000000000:ℚ) (1352854139862,1356715734838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990)⟩,⟨powerIntervalFromScaled (27039766772798619/200000000000000000:ℚ) (542196786346,544453317306), powerIntervalFromScaled (38912152396715071/125000000000000000:ℚ) (1827041493423,1831472283788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14295043060772,14318386371162), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (13669857402316113/250000000000000000:ℚ) (145040033479,145917574093), powerIntervalFromScaled (54995878682162687/250000000000000000:ℚ) (1101822559415,1105290818255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (19974517555737313/250000000000000000:ℚ) (252006247866,253331473380), powerIntervalFromScaled (58079722204708887/250000000000000000:ℚ) (1192958674142,1196578299953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (47821326580666113/250000000000000000:ℚ) (898839907279,901930870878), powerIntervalFromScaled (95843422211362687/250000000000000000:ℚ) (2474545830652,2479474889817)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15780816097385,15813724175141)⟩,⟨powerIntervalFromScaled (58877135988897831/500000000000000000:ℚ) (443368777456,445341677550), powerIntervalFromScaled (208254626333396209/1000000000000000000:ℚ) (1017303798580,1020622074007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12744301357188,12758420962783)⟩,⟨powerIntervalFromScaled (97275694902403791/1000000000000000000:ℚ) (335664851969,337292213546), powerIntervalFromScaled (90164754909802169/500000000000000000:ℚ) (824842971352,827780799415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846)⟩,⟨powerIntervalFromScaled (140024657551397831/500000000000000000:ℚ) (1566138564656,1570281362746), powerIntervalFromScaled (385202164603896209/1000000000000000000:ℚ) (2491755844391,2496694527612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15780816097385,15813724175141), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16293852547890,16330215915370)⟩,⟨powerIntervalFromScaled (130532986991494803/1000000000000000000:ℚ) (515156970138,517338675743), powerIntervalFromScaled (224886783627642527/1000000000000000000:ℚ) (1137776745779,1141305958316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12744301357188,12758420962783), powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341)⟩,⟨powerIntervalFromScaled (86309748275257473/1000000000000000000:ℚ) (281995663527,283433180961), powerIntervalFromScaled (173118487028205197/1000000000000000000:ℚ) (777239865546,780074217723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837)⟩,⟨powerIntervalFromScaled (306266552991594803/1000000000000000000:ℚ) (1784193037559,1788580396194), powerIntervalFromScaled (415796485774342527/1000000000000000000:ℚ) (2785183342330,2790260949168)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16293852547890,16330215915370), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16553718322315,16591860364910)⟩,⟨powerIntervalFromScaled (81028202303063413/500000000000000000:ℚ) (705965024509,708636573125), powerIntervalFromScaled (53368120337760317/250000000000000000:ℚ) (1054642630043,1058028354175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13433382056778,13451499131851)⟩,⟨powerIntervalFromScaled (25140910488714683/250000000000000000:ℚ) (352317809635,354001482599), powerIntervalFromScaled (73589561497336587/500000000000000000:ℚ) (613574513261,616019540348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18520102151951,18572291594158)⟩,⟨powerIntervalFromScaled (175813321123013413/500000000000000000:ℚ) (2181791155819,2186529328037), powerIntervalFromScaled (102878901068960317/250000000000000000:ℚ) (2743512835775,2748573512291)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16553718322315,16591860364910), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16815819891711,16855774911044)⟩,⟨powerIntervalFromScaled (167616206391813803/1000000000000000000:ℚ) (741519204327,744273187994), powerIntervalFromScaled (110052326865500169/500000000000000000:ℚ) (1102706466626,1106176243826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13433382056778,13451499131851), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13667462486456,13686974872594)⟩,⟨powerIntervalFromScaled (48387675056999831/500000000000000000:ℚ) (333152926829,334771693298), powerIntervalFromScaled (144417420161886197/1000000000000000000:ℚ) (596876158932,599278205746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18520102151951,18572291594158), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867)⟩,⟨powerIntervalFromScaled (364254589355413803/1000000000000000000:ℚ) (2296853827994,2301673318596), powerIntervalFromScaled (212691520356650169/500000000000000000:ℚ) (2879210386083,2884322950101)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16815819891711,16855774911044), powerIntervalFromScaled (32813390417/25697472000:ℚ) (17080160305369,17121962812914)⟩,⟨powerIntervalFromScaled (172749754785095751/1000000000000000000:ℚ) (774829638372,777658642733), powerIntervalFromScaled (9052511302895339/40000000000000000:ℚ) (1148300881747,1151847626882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13667462486456,13686974872594), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13903741854159,13924681335107)⟩,⟨powerIntervalFromScaled (3736614608332661/40000000000000000:ℚ) (316438773976,317999649633), powerIntervalFromScaled (142085985740404249/1000000000000000000:ℚ) (582892332558,585257873343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847)⟩,⟨powerIntervalFromScaled (376556421520995751/1000000000000000000:ℚ) (2410711020130,2415602882203), powerIntervalFromScaled (17557139514627339/40000000000000000:ℚ) (3013722443547,3018877440239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (17080160305369,17121962812914), powerIntervalFromScaled (826156537/642436800:ℚ) (17346742594974,17390427311076)⟩,⟨powerIntervalFromScaled (88727069673279513/500000000000000000:ℚ) (805755151071,808651971806), powerIntervalFromScaled (232093708090186741/1000000000000000000:ℚ) (1191274749971,1194891671508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13903741854159,13924681335107), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894)⟩,⟨powerIntervalFromScaled (90486821628013259/1000000000000000000:ℚ) (302092734734,303602917087), powerIntervalFromScaled (70093852887220487/500000000000000000:ℚ) (571583599080,573919267393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203)⟩,⟨powerIntervalFromScaled (194264712716729513/500000000000000000:ℚ) (2523168486644,2528124300080), powerIntervalFromScaled (452148995302886741/1000000000000000000:ℚ) (3146848930583,3152037493411)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17346742594974,17390427311076), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17615569774838,17661171627742)⟩,⟨powerIntervalFromScaled (181726513990737611/1000000000000000000:ℚ) (834167247711,837124877353), powerIntervalFromScaled (118722170634197427/500000000000000000:ℚ) (1231488148887,1235168733144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14382910472438,14406800381731)⟩,⟨powerIntervalFromScaled (43996391666352573/500000000000000000:ℚ) (290041010304,291507855260), powerIntervalFromScaled (138725402283062389/1000000000000000000:ℚ) (562919639131,565232205306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763)⟩,⟨powerIntervalFromScaled (400170950605037611/1000000000000000000:ℚ) (2634040974696,2639052838979), powerIntervalFromScaled (232520840885247427/500000000000000000:ℚ) (3278398097182,3283611940204)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17615569774838,17661171627742), powerIntervalFromScaled (66791136149/51394944000:ℚ) (17750826135890,17797399719995)⟩,⟨powerIntervalFromScaled (49292315988823589/250000000000000000:ℚ) (939394448354,942565600206), powerIntervalFromScaled (114340867932021373/500000000000000000:ℚ) (1165851175561,1169426852873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14382910472438,14406800381731), powerIntervalFromScaled (20302007399/17131648000:ℚ) (14504082051447,14528729778420)⟩,⟨powerIntervalFromScaled (49092629146728627/500000000000000000:ℚ) (340246330366,341889299414), powerIntervalFromScaled (31524166571176411/250000000000000000:ℚ) (489853236294,491963085076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763), powerIntervalFromScaled (282429058909/205579776000:ℚ) (20047696961174,20111468304066)⟩,⟨powerIntervalFromScaled (105770894090998589/250000000000000000:ℚ) (2856567612166,2861672163704), powerIntervalFromScaled (230044297135571373/500000000000000000:ℚ) (3227660141353,3232865142020)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (66791136149/51394944000:ℚ) (17750826135890,17797399719995), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17886644842111,17934198967008)⟩,⟨powerIntervalFromScaled (99544865076311281/500000000000000000:ℚ) (952751943422,955948954323), powerIntervalFromScaled (230919821018349667/1000000000000000000:ℚ) (1182508391933,1186111180278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20302007399/17131648000:ℚ) (14504082051447,14528729778420), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970)⟩,⟨powerIntervalFromScaled (97378086685450333/1000000000000000000:ℚ) (336179627074,337808746744), powerIntervalFromScaled (62792339145838719/500000000000000000:ℚ) (486958789010,489060300945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (20047696961174,20111468304066), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574)⟩,⟨powerIntervalFromScaled (214388406340511281/500000000000000000:ℚ) (2912730976851,2917854937189), powerIntervalFromScaled (466161892374949667/1000000000000000000:ℚ) (3289907551475,3295123243961)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997)⟩ ![
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17886644842111,17934198967008), powerIntervalFromScaled (896758377/685265920:ℚ) (18023026265499,18071569766499)⟩,⟨powerIntervalFromScaled (200900852632553307/1000000000000000000:ℚ) (965402946657,968624202306), powerIntervalFromScaled (23304843398868327/100000000000000000:ℚ) (1198419404278,1202047776356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14748083337513,14774271144500)⟩,⟨powerIntervalFromScaled (9668142821121673/100000000000000000:ℚ) (332682062193,334299214487), powerIntervalFromScaled (125183010958146693/1000000000000000000:ℚ) (484691790676,486786755839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20396110334573,20462599815343)⟩,⟨powerIntervalFromScaled (434385958711053307/1000000000000000000:ℚ) (2968398836331,2973540510815), powerIntervalFromScaled (47215143887308327/100000000000000000:ℚ) (3351660346958,3356884987605)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (896758377/685265920:ℚ) (18023026265499,18071569766499), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18159970777007,18209512515084)⟩,⟨powerIntervalFromScaled (202602295858608739/1000000000000000000:ℚ) (977335366350,980579272679), powerIntervalFromScaled (235067214838113289/1000000000000000000:ℚ) (1213570886480,1217223340715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14748083337513,14774271144500), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14870913844940,14897883968829)⟩,⟨powerIntervalFromScaled (96095639787386711/1000000000000000000:ℚ) (329750009077,331357088479), powerIntervalFromScaled (124891996939991261/1000000000000000000:ℚ) (483051389447,485141607916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20396110334573,20462599815343), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378)⟩,⟨powerIntervalFromScaled (439910702766008739/1000000000000000000:ℚ) (3023550877100,3028708634026), powerIntervalFromScaled (478056899267513289/1000000000000000000:ℚ) (3412897449235,3418129361973)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677)⟩ ![
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18159970777007,18209512515084), powerIntervalFromScaled (3983683553/3023232000:ℚ) (18297478746550,18348027608281)⟩,⟨powerIntervalFromScaled (204193727725006387/1000000000000000000:ℚ) (988537762338,991802744248), powerIntervalFromScaled (236975807307932937/1000000000000000000:ℚ) (1227950128854,1231625188086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14870913844940,14897883968829), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14994298126828,15022058788479)⟩,⟨powerIntervalFromScaled (95621074672267063/1000000000000000000:ℚ) (327380637753,328979550105), powerIntervalFromScaled (124711965481693613/1000000000000000000:ℚ) (482037453075,484124733621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20747788100024,20817048961645)⟩,⟨powerIntervalFromScaled (445350736498806387/1000000000000000000:ℚ) (3078167220501,3083339490441), powerIntervalFromScaled (483877942644332937/1000000000000000000:ℚ) (3473598202339,3478835778015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983683553/3023232000:ℚ) (18297478746550,18348027608281), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18435550543009,18487115440516)⟩,⟨powerIntervalFromScaled (205674819483382697/1000000000000000000:ℚ) (998999337138,1002283837197), powerIntervalFromScaled (238773858738531223/1000000000000000000:ℚ) (1241545029736,1245241239885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14994298126828,15022058788479), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688)⟩,⟨powerIntervalFromScaled (95258082544268777/1000000000000000000:ℚ) (325571938668,327164600074), powerIntervalFromScaled (124643242488817303/1000000000000000000:ℚ) (481650581658,483736740425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20747788100024,20817048961645), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087)⟩,⟨powerIntervalFromScaled (450705754830782697/1000000000000000000:ℚ) (3132228411314,3137413686405), powerIntervalFromScaled (489614241595631223/1000000000000000000:ℚ) (3533742362205,3538984057887)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18435550543009,18487115440516), powerIntervalFromScaled (68188362527/51394944000:ℚ) (18574186534242,18626776405135)⟩,⟨powerIntervalFromScaled (41409049134362051/200000000000000000:ℚ) (1008709928236,1012012405338), powerIntervalFromScaled (240461019992669573/1000000000000000000:ℚ) (1254344088050,1258060016747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688), powerIntervalFromScaled (48865293/40309760:ℚ) (15242729601269,15272096109419)⟩,⟨powerIntervalFromScaled (95007009578930427/1000000000000000000:ℚ) (324322744047,325911079796), powerIntervalFromScaled (24937230119837949/200000000000000000:ℚ) (481892118530,483978977714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087), powerIntervalFromScaled (289121423287/205579776000:ℚ) (21102735102793,21174820926638)⟩,⟨powerIntervalFromScaled (91195091176342051/200000000000000000:ℚ) (3185715407035,3190912240262), powerIntervalFromScaled (495265472142969573/1000000000000000000:ℚ) (3593310086602,3598554424869)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (68188362527/51394944000:ℚ) (18574186534242,18626776405135), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18713387087084,18767010894405)⟩,⟨powerIntervalFromScaled (41660936809241309/200000000000000000:ℚ) (1017660001447,1020978929448), powerIntervalFromScaled (242036945381492597/1000000000000000000:ℚ) (1266336396791,1270070631972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15242729601269,15272096109419), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15367777584448,15397959455366)⟩,⟨powerIntervalFromScaled (94868198522407403/1000000000000000000:ℚ) (323632746650,325218690158), powerIntervalFromScaled (24968201850218691/200000000000000000:ℚ) (482764159223,484853545740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (21102735102793,21174820926638), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237)⟩,⟨powerIntervalFromScaled (92231908180261309/200000000000000000:ℚ) (3238609567806,3243816572258), powerIntervalFromScaled (500831313664692597/1000000000000000000:ℚ) (3652281925673,3657527493884)⟩⟩])

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18713387087084,18767010894405), powerIntervalFromScaled (22884701551/17131648000:ℚ) (18853152567358,18907819299523)⟩,⟨powerIntervalFromScaled (209452815512898087/1000000000000000000:ℚ) (1025840645299,1029174511613), powerIntervalFromScaled (243501292592804853/1000000000000000000:ℚ) (1277511637370,1281262785850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15367777584448,15397959455366), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15493380923358,15524386485965)⟩,⟨powerIntervalFromScaled (94841988762995147/1000000000000000000:ℚ) (323502515759,325088007517), powerIntervalFromScaled (125108134750701913/1000000000000000000:ℚ) (484269558466,486363302610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21460956157722,21535920861843)⟩,⟨powerIntervalFromScaled (466257714203098087/1000000000000000000:ℚ) (3290892646957,3296108495069), powerIntervalFromScaled (506311448824804853/1000000000000000000:ℚ) (3710638813027,3715884262573)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (183/256:ℚ) (4778201647734,4794268607169)⟩ ![
    ⟨⟨powerIntervalFromScaled (22884701551/17131648000:ℚ) (18853152567358,18907819299523), powerIntervalFromScaled (137541080369/102789888000:ℚ) (18923247269326,18978438842482)⟩,⟨powerIntervalFromScaled (216980380173959039/1000000000000000000:ℚ) (1079980993096,1083411409316), powerIntervalFromScaled (237777405807528529/1000000000000000000:ℚ) (1234005144183,1237689650184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15493380923358,15524386485965), powerIntervalFromScaled (25154170493/20557977600:ℚ) (15556390973862,15587811514053)⟩,⟨powerIntervalFromScaled (101285327035371471/1000000000000000000:ℚ) (356006718832,357702711543), powerIntervalFromScaled (118996784226040961/1000000000000000000:ℚ) (450199689344,452193134043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21460956157722,21535920861843), powerIntervalFromScaled (583819816889/411159552000:ℚ) (21551023553481,21626716441659)⟩,⟨powerIntervalFromScaled (477760739210359039/1000000000000000000:ℚ) (3409818126106,3415049710791), powerIntervalFromScaled (502605165725228529/1000000000000000000:ℚ) (3671139577061,3676385251211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4778201647734,4794268607169), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (137541080369/102789888000:ℚ) (18923247269326,18978438842482), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18993483339880,19049202010621)⟩,⟨powerIntervalFromScaled (1087493971309519/5000000000000000:ℚ) (1083741580989,1087178557373), powerIntervalFromScaled (119198589724392277/500000000000000000:ℚ) (1238693108580,1242384899404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25154170493/20557977600:ℚ) (15556390973862,15587811514053), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402)⟩,⟨powerIntervalFromScaled (50692629786557723/500000000000000000:ℚ) (356518474835,358216172313), powerIntervalFromScaled (595934176422481/5000000000000000:ℚ) (451247409049,453243991704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (583819816889/411159552000:ℚ) (21551023553481,21626716441659), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445)⟩,⟨powerIntervalFromScaled (2401382113387019/5000000000000000:ℚ) (3436002645888,3441236894053), powerIntervalFromScaled (252624510165592277/500000000000000000:ℚ) (3699302573277,3704548148865)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (185/256:ℚ) (4893841267106,4909763366775)⟩ ![
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18993483339880,19049202010621), powerIntervalFromScaled (9200454833/6852659200:ℚ) (19063860824465,19120108852541)⟩,⟨powerIntervalFromScaled (8719569155206001/40000000000000000:ℚ) (1087302974814,1090746146703), powerIntervalFromScaled (238988843278365429/1000000000000000000:ℚ) (1243173645923,1246872375574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402), powerIntervalFromScaled (126236594591/102789888000:ℚ) (15682828081625,15715084857214)⟩,⟨powerIntervalFromScaled (101513556254334571/1000000000000000000:ℚ) (357175821765,358875707465), powerIntervalFromScaled (4776204162985999/40000000000000000:ℚ) (452451629856,454451814898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445), powerIntervalFromScaled (117210121003/82231910400:ℚ) (21731773425147,21808932874769)⟩,⟨powerIntervalFromScaled (19310819600366001/40000000000000000:ℚ) (3462024071234,3467260684576), powerIntervalFromScaled (507871245501165429/1000000000000000000:ℚ) (3727301716585,3732546891330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4893841267106,4909763366775), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (9200454833/6852659200:ℚ) (19063860824465,19120108852541), powerIntervalFromScaled (69119846779/51394944000:ℚ) (19134379768465,19191159416777)⟩,⟨powerIntervalFromScaled (27306455647319853/125000000000000000:ℚ) (1090664260639,1094113264645), powerIntervalFromScaled (119776177913711743/500000000000000000:ℚ) (1247445711993,1251151036158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126236594591/102789888000:ℚ) (15682828081625,15715084857214), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15746255236527,15778933276617)⟩,⟨powerIntervalFromScaled (50835129094288257/500000000000000000:ℚ) (357979221947,359681779711), powerIntervalFromScaled (14956453638180147/125000000000000000:ℚ) (453812953680,455817205564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117210121003/82231910400:ℚ) (21731773425147,21808932874769), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079)⟩,⟨powerIntervalFromScaled (60655363155844853/125000000000000000:ℚ) (3487880252228,3493118939659), powerIntervalFromScaled (255235901428811743/500000000000000000:ℚ) (3755134771862,3760379251106)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (187/256:ℚ) (5010990861153,5026753561313)⟩ ![
    ⟨⟨powerIntervalFromScaled (69119846779/51394944000:ℚ) (19134379768465,19191159416777), powerIntervalFromScaled (138472564621/102789888000:ℚ) (19205040217202,19262353751800)⟩,⟨powerIntervalFromScaled (218886004490794303/1000000000000000000:ℚ) (1093824562051,1097279035961), powerIntervalFromScaled (240087675821890953/1000000000000000000:ℚ) (1251508298966,1255219874915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15746255236527,15778933276617), powerIntervalFromScaled (42234112239/34263296000:ℚ) (15809821523749,15842922930662)⟩,⟨powerIntervalFromScaled (101855406291909047/1000000000000000000:ℚ) (358929192619,360634906608), powerIntervalFromScaled (119926448703005697/1000000000000000000:ℚ) (455332031859,457340814973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21913343898821,21991983535702)⟩,⟨powerIntervalFromScaled (487693632609694303/1000000000000000000:ℚ) (3513569061454,3518809539046), powerIntervalFromScaled (513050654212090953/1000000000000000000:ℚ) (3782799526271,3788043022925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5010990861153,5026753561313), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (138472564621/102789888000:ℚ) (19205040217202,19262353751800), powerIntervalFromScaled (11558786307/8565824000:ℚ) (19275842215934,19333691906015)⟩,⟨powerIntervalFromScaled (27411533541496023/125000000000000000:ℚ) (1096783040093,1100242622777), powerIntervalFromScaled (240594762180137343/1000000000000000000:ℚ) (1255360435337,1259077921831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42234112239/34263296000:ℚ) (15809821523749,15842922930662), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15873526991931,15907053871321)⟩,⟨powerIntervalFromScaled (102069041289262657/1000000000000000000:ℚ) (360026305982,361735660597), powerIntervalFromScaled (15028700126666477/125000000000000000:ℚ) (457009565109,459023343691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21913343898821,21991983535702), powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842)⟩,⟨powerIntervalFromScaled (61265329561733523/125000000000000000:ℚ) (3539088393771,3544330384708), powerIntervalFromScaled (515607761562837343/1000000000000000000:ℚ) (3810293789042,3815536023538)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (189/256:ℚ) (5129653680708,5145242249172)⟩ ![
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (19275842215934,19333691906015), powerIntervalFromScaled (138938306747/102789888000:ℚ) (19346785809860,19405173927762)⟩,⟨powerIntervalFromScaled (54917599599130683/250000000000000000:ℚ) (1099538893230,1103003224541), powerIntervalFromScaled (241073574010926843/1000000000000000000:ℚ) (1259001185870,1262724243061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15873526991931,15907053871321), powerIntervalFromScaled (127168078843/102789888000:ℚ) (15937371689640,15971326150492)⟩,⟨powerIntervalFromScaled (102311203716073157/1000000000000000000:ℚ) (361271189190,362984668999), powerIntervalFromScaled (30140281000944317/250000000000000000:ℚ) (458846303442,460865541492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842), powerIntervalFromScaled (590512181267/411159552000:ℚ) (22095735567075,22175869058587)⟩,⟨powerIntervalFromScaled (123132470367305683/250000000000000000:ℚ) (3564436166093,3569679400618), powerIntervalFromScaled (518143087093426843/1000000000000000000:ℚ) (3837615391265,3842856091504)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5129653680708,5145242249172), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (138938306747/102789888000:ℚ) (19346785809860,19405173927762), powerIntervalFromScaled (13917117781/10278988800:ℚ) (19417871044117,19476799865317)⟩,⟨powerIntervalFromScaled (27502544569686287/125000000000000000:ℚ) (1102091357319,1105560078002), powerIntervalFromScaled (60381017652984887/250000000000000000:ℚ) (1262429651557,1266157940893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127168078843/102789888000:ℚ) (15937371689640,15971326150492), powerIntervalFromScaled (21233491651/17131648000:ℚ) (16001355665370,16035739819996)⟩,⟨powerIntervalFromScaled (25645483480040113/250000000000000000:ℚ) (362664524311,364382613968), powerIntervalFromScaled (15115131933063713/125000000000000000:ℚ) (460843046056,462868207248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (22095735567075,22175869058587), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902)⟩,⟨powerIntervalFromScaled (61864416534873787/125000000000000000:ℚ) (3589610317189,3594854532551), powerIntervalFromScaled (130164148292609887/250000000000000000:ℚ) (3864762185685,3870001086982)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (191/256:ℚ) (5249832948906,5265232462359)⟩ ![
    ⟨⟨powerIntervalFromScaled (13917117781/10278988800:ℚ) (19417871044117,19476799865317), powerIntervalFromScaled (2733412723/2015488000:ℚ) (19489097963780,19548569766889)⟩,⟨powerIntervalFromScaled (220342104863937929/1000000000000000000:ℚ) (1104439705595,1107912457187), powerIntervalFromScaled (60486552866888597/250000000000000000:ℚ) (1265644969583,1269378153706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (16001355665370,16035739819996), powerIntervalFromScaled (127633820969/102789888000:ℚ) (16065478967545,16100294931578)⟩,⟨powerIntervalFromScaled (25720318015886403/250000000000000000:ℚ) (364207048233,365930232405), powerIntervalFromScaled (121309433010762071/1000000000000000000:ℚ) (463000641194,465032188784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902), powerIntervalFromScaled (592742969393/411159552000:ℚ) (22278949020664,22360590075634)⟩,⟨powerIntervalFromScaled (497278953837337929/1000000000000000000:ℚ) (3614608807470,3619853747874), powerIntervalFromScaled (130787060585513597/250000000000000000:ℚ) (3891732046505,3896968891542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5249832948906,5265232462359), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733412723/2015488000:ℚ) (19489097963780,19548569766889), powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624)⟩,⟨powerIntervalFromScaled (55158901384790771/250000000000000000:ℚ) (1106583248665,1110059673398), powerIntervalFromScaled (121169978123609643/500000000000000000:ℚ) (1268646313304,1272384055954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127633820969/102789888000:ℚ) (16065478967545,16100294931578), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907)⟩,⟨powerIntervalFromScaled (51604629062240357/500000000000000000:ℚ) (365899552539,367628315824), powerIntervalFromScaled (30431573521084229/250000000000000000:ℚ) (465319985972,467358382709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (22278949020664,22360590075634), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511)⟩,⟨powerIntervalFromScaled (124905177806890771/250000000000000000:ℚ) (3639429618798,3644675035348), powerIntervalFromScaled (262808998667959643/500000000000000000:ℚ) (3918522869192,3923757407963)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (193/256:ℚ) (5371531861711,5386727207004)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624), powerIntervalFromScaled (139869790999/102789888000:ℚ) (19631977039320,19692541654605)⟩,⟨powerIntervalFromScaled (55225205244916481/250000000000000000:ℚ) (1108521334518,1112001075221), powerIntervalFromScaled (30338158100484049/125000000000000000:ℚ) (1271432892241,1275174858155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907), powerIntervalFromScaled (8539970873/6852659200:ℚ) (16194143744564,16229829687577)⟩,⟨powerIntervalFromScaled (12945741487365951/125000000000000000:ℚ) (367742883333,369477710179), powerIntervalFromScaled (30542918988758519/250000000000000000:ℚ) (467802026168,469847734202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511), powerIntervalFromScaled (594973757519/411159552000:ℚ) (22462984848540,22546147217144)⟩,⟨powerIntervalFromScaled (125485142425266481/250000000000000000:ℚ) (3664070754291,3669316404941), powerIntervalFromScaled (66008227632221549/125000000000000000:ℚ) (3945132570295,3950364560052)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5371531861711,5386727207004), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (139869790999/102789888000:ℚ) (19631977039320,19692541654605), powerIntervalFromScaled (23350443677/17131648000:ℚ) (19703629285044,19764743736849)⟩,⟨powerIntervalFromScaled (221137713752881173/1000000000000000000:ℚ) (1110253348545,1113736048547), powerIntervalFromScaled (243042097171612241/1000000000000000000:ℚ) (1274003952075,1277749806887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8539970873/6852659200:ℚ) (16194143744564,16229829687577), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16258685315896,16294809435108)⟩,⟨powerIntervalFromScaled (103951333002487759/1000000000000000000:ℚ) (369737941029,371479315653), powerIntervalFromScaled (122645615722718827/1000000000000000000:ℚ) (470447755999,472501236786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (22462984848540,22546147217144), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024)⟩,⟨powerIntervalFromScaled (504238494674881173/1000000000000000000:ℚ) (3688530238136,3693775887631), powerIntervalFromScaled (530491676589112241/1000000000000000000:ℚ) (3971559087256,3976788292456)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (195/256:ℚ) (5494753588423,5509729463845)⟩ ![
    ⟨⟨powerIntervalFromScaled (23350443677/17131648000:ℚ) (19703629285044,19764743736849), powerIntervalFromScaled (1122684265/822319104:ℚ) (19775423395867,19837089975310)⟩,⟨powerIntervalFromScaled (44269249319212639/200000000000000000:ℚ) (1111778713573,1115264016603), powerIntervalFromScaled (9734016542585781/40000000000000000:ℚ) (1276358774662,1280108184803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16258685315896,16294809435108), powerIntervalFromScaled (7562665013/6046464000:ℚ) (16323366406651,16359930830944)⟩,⟨powerIntervalFromScaled (4174620034878219/40000000000000000:ℚ) (371885680101,373634086403), powerIntervalFromScaled (24629630063747361/200000000000000000:ℚ) (473258217853,475319932064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22647843637861,22732541111525)⟩,⟨powerIntervalFromScaled (101302890346172639/200000000000000000:ℚ) (3712806115412,3718051535237), powerIntervalFromScaled (21315821087445781/40000000000000000:ℚ) (3997800378240,4003026570496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5494753588423,5509729463845), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (1122684265/822319104:ℚ) (19775423395867,19837089975310), powerIntervalFromScaled (35142101047/25697472000:ℚ) (19847359416560,19909580417876)⟩,⟨powerIntervalFromScaled (221526382414143383/1000000000000000000:ℚ) (1113096889910,1116584439994), powerIntervalFromScaled (243630174374726713/1000000000000000000:ℚ) (1278496678051,1282249310644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562665013/6046464000:ℚ) (16323366406651,16359930830944), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16388187064896,16425193926454)⟩,⟨powerIntervalFromScaled (104808474767473287/1000000000000000000:ℚ) (374187108795,375943030277), powerIntervalFromScaled (123679316507456617/1000000000000000000:ℚ) (476234502003,478304909423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22647843637861,22732541111525), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904)⟩,⟨powerIntervalFromScaled (508768406613543383/1000000000000000000:ℚ) (3736896451910,3742141420235), powerIntervalFromScaled (535277336277526713/1000000000000000000:ℚ) (4023854421962,4029077379981)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (197/256:ℚ) (5619501272177,5634242188702)⟩ ![
    ⟨⟨powerIntervalFromScaled (35142101047/25697472000:ℚ) (19847359416560,19909580417876), powerIntervalFromScaled (46933758417/34263296000:ℚ) (19919437391837,19982215112376)⟩,⟨powerIntervalFromScaled (110839042139132081/500000000000000000:ℚ) (1114207375396,1117696816761), powerIntervalFromScaled (243881340170514823/1000000000000000000:ℚ) (1280417016520,1284172539281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16388187064896,16425193926454), powerIntervalFromScaled (129031047347/102789888000:ℚ) (16453147338628,16490598772934)⟩,⟨powerIntervalFromScaled (105280293773685177/1000000000000000000:ℚ) (376643288803,378407208476), powerIntervalFromScaled (62119575444067919/500000000000000000:ℚ) (479377746292,481457305727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904), powerIntervalFromScaled (599435333771/411159552000:ℚ) (22833525974002,22919772385300)⟩,⟨powerIntervalFromScaled (255500162614232081/500000000000000000:ℚ) (3760799333960,3766043635585), powerIntervalFromScaled (537637067462914823/1000000000000000000:ℚ) (4049719217518,4054938727052)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5619501272177,5634242188702), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (46933758417/34263296000:ℚ) (19919437391837,19982215112376), powerIntervalFromScaled (70517073157/51394944000:ℚ) (19991657366348,20054994106571)⟩,⟨powerIntervalFromScaled (221801315424825761/1000000000000000000:ℚ) (1115109705481,1118600682451), powerIntervalFromScaled (244103871694971887/1000000000000000000:ℚ) (1282119180614,1285877261748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129031047347/102789888000:ℚ) (16453147338628,16490598772934), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16518247275772,16556145421603)⟩,⟨powerIntervalFromScaled (105780996801828113/1000000000000000000:ℚ) (379255334902,381027735203), powerIntervalFromScaled (124827689896074239/1000000000000000000:ℚ) (482689135790,484778304964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (599435333771/411159552000:ℚ) (22833525974002,22919772385300), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22926676154578,23013702234739)⟩,⟨powerIntervalFromScaled (513210173641325761/1000000000000000000:ℚ) (3784512868274,3789756294573), powerIntervalFromScaled (539974684511771887/1000000000000000000:ℚ) (4075392784229,4080608638021)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (70517073157/51394944000:ℚ) (19991657366348,20054994106571), powerIntervalFromScaled (1179165737/856582400:ℚ) (20136523491383,20200985184786)⟩,⟨powerIntervalFromScaled (26840752186174653/125000000000000000:ℚ) (1063675548465,1067077303564), powerIntervalFromScaled (125802251763325439/500000000000000000:ℚ) (1339904509967,1343747557413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16518247275772,16556145421603), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029)⟩,⟨powerIntervalFromScaled (49863790974524561/500000000000000000:ℚ) (348059362603,349728745048), powerIntervalFromScaled (16576873946025347/125000000000000000:ℚ) (527169145502,529384335741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22926676154578,23013702234739), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254)⟩,⟨powerIntervalFromScaled (63528487039049653/125000000000000000:ℚ) (3731115010892,3736360107808), powerIntervalFromScaled (275862529936725439/500000000000000000:ℚ) (4205211806566,4210405676261)⟩⟩])

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20136523491383,20200985184786), powerIntervalFromScaled (70982815283/51394944000:ℚ) (20281958147688,20347554033366)⟩,⟨powerIntervalFromScaled (21474417928148843/100000000000000000:ℚ) (1063806598808,1067208585677), powerIntervalFromScaled (251934937592604101/1000000000000000000:ℚ) (1342468503883,1346315237818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16780044614567,16819751060026)⟩,⟨powerIntervalFromScaled (100845359741395899/1000000000000000000:ℚ) (353756382880,355444866744), powerIntervalFromScaled (13402153669111157/100000000000000000:ℚ) (535333201420,537570925646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23301338657315,23391518199325)⟩,⟨powerIntervalFromScaled (51245132061008843/100000000000000000:ℚ) (3776364469147,3781608220166), powerIntervalFromScaled (556331354188504101/1000000000000000000:ℚ) (4256449457302,4261633068793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (70982815283/51394944000:ℚ) (20281958147688,20347554033366), powerIntervalFromScaled (35607843173/25697472000:ℚ) (20427961690339,20494701032153)⟩,⟨powerIntervalFromScaled (26830964373206523/125000000000000000:ℚ) (1063110597751,1066511353436), powerIntervalFromScaled (10086009298675907/40000000000000000:ℚ) (1344139904960,1347989038258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16780044614567,16819751060026), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16911782505407,16952406018717)⟩,⟨powerIntervalFromScaled (4083170755068093/40000000000000000:ℚ) (360078855641,361788384515), powerIntervalFromScaled (16942954790805977/125000000000000000:ℚ) (544212162551,546474192143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23301338657315,23391518199325), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987)⟩,⟨powerIntervalFromScaled (64573220743544023/125000000000000000:ℚ) (3820825874078,3826067550093), powerIntervalFromScaled (22433946002011907/40000000000000000:ℚ) (4306885642899,4312058298410)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (35607843173/25697472000:ℚ) (20427961690339,20494701032153), powerIntervalFromScaled (23816185803/17131648000:ℚ) (20574534473467,20642426559995)⟩,⟨powerIntervalFromScaled (214436338806136613/1000000000000000000:ℚ) (1061585993526,1064984050004), powerIntervalFromScaled (252250081496731581/1000000000000000000:ℚ) (1344915285289,1348765530669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16911782505407,16952406018717), powerIntervalFromScaled (65563443457/51394944000:ℚ) (17044080383981,17085629612063)⟩,⟨powerIntervalFromScaled (103429613296468419/1000000000000000000:ℚ) (367038030434,368770540258), powerIntervalFromScaled (137181579687063387/1000000000000000000:ℚ) (553817839344,556105930632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23679303485497,23772692392449)⟩,⟨powerIntervalFromScaled (520630968947536613/1000000000000000000:ℚ) (3864485132087,3869724053119), powerIntervalFromScaled (565276664742131581/1000000000000000000:ℚ) (4356505362436,4361666418158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (23816185803/17131648000:ℚ) (20574534473467,20642426559995), powerIntervalFromScaled (527069327/377904000:ℚ) (20721676850268,20790730994751)⟩,⟨powerIntervalFromScaled (214109767394841411/1000000000000000000:ℚ) (1059231863454,1062625745966), powerIntervalFromScaled (50446836129740509/200000000000000000:ℚ) (1344791797442,1348641865754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (17044080383981,17085629612063), powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867)⟩,⟨powerIntervalFromScaled (20979338867939491/200000000000000000:ℚ) (374645976375,376403393839), powerIntervalFromScaled (138935641553758589/1000000000000000000:ℚ) (564162724682,566478617138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23679303485497,23772692392449), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107)⟩,⟨powerIntervalFromScaled (524586668597841411/1000000000000000000:ℚ) (3907328459919,3912563994195), powerIntervalFromScaled (113923023616860509/200000000000000000:ℚ) (4405293919599,4410442784782)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20721676850268,20790730994751), powerIntervalFromScaled (14382859907/10278988800:ℚ) (20869389173007,20939614713293)⟩,⟨powerIntervalFromScaled (53416929951717983/250000000000000000:ℚ) (1056047920239,1059436145608), powerIntervalFromScaled (126051114230820529/500000000000000000:ℚ) (1343767178464,1347615776955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17310357618084,17353784320784)⟩,⟨powerIntervalFromScaled (53240405394629471/500000000000000000:ℚ) (382915561094,384699801958), powerIntervalFromScaled (35201525579982017/250000000000000000:ℚ) (575259978051,577605392430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107), powerIntervalFromScaled (61393545659/41115955200:ℚ) (24060575252381,24157229752554)⟩,⟨powerIntervalFromScaled (132113151553567983/250000000000000000:ℚ) (3949342380536,3954573943551), powerIntervalFromScaled (286931866193870529/500000000000000000:ℚ) (4453236918721,4458373054748)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (14382859907/10278988800:ℚ) (20869389173007,20939614713293), powerIntervalFromScaled (12024528433/8565824000:ℚ) (21017671793022,21089078091517)⟩,⟨powerIntervalFromScaled (213109917457974201/1000000000000000000:ℚ) (1052034519139,1055415594080), powerIntervalFromScaled (50370785200092233/200000000000000000:ℚ) (1341839754523,1345685585094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17310357618084,17353784320784), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17444337727773,17488716242330)⟩,⟨powerIntervalFromScaled (21636451783647767/200000000000000000:ℚ) (391860428304,393673395653), powerIntervalFromScaled (142793238034325799/1000000000000000000:ℚ) (587123408881,589500045318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (24060575252381,24157229752554), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594)⟩,⟨powerIntervalFromScaled (532228525395374201/1000000000000000000:ℚ) (3990513719252,3995740772819), powerIntervalFromScaled (115604446481632233/200000000000000000:ℚ) (4500320261029,4505443180477)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (12024528433/8565824000:ℚ) (21017671793022,21089078091517), powerIntervalFromScaled (72380041661/51394944000:ℚ) (21166525060733,21239121504348)⟩,⟨powerIntervalFromScaled (42487216816619523/200000000000000000:ℚ) (1047192666067,1050565085483), powerIntervalFromScaled (62872244202972793/250000000000000000:ℚ) (1339008446242,1342850203684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17444337727773,17488716242330), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17578879333534,17624218410883)⟩,⟨powerIntervalFromScaled (27500333133652207/250000000000000000:ℚ) (401494974259,403338556667), powerIntervalFromScaled (28979464488360477/200000000000000000:ℚ) (599767459217,602176995273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24445158543947,24545135189249)⟩,⟨powerIntervalFromScaled (107182834396379523/200000000000000000:ℚ) (4030829600076,4036051651376), powerIntervalFromScaled (145522586325497793/250000000000000000:ℚ) (4546530141104,4551639406808)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (72380041661/51394944000:ℚ) (21166525060733,21239121504348), powerIntervalFromScaled (18153228181/12848736000:ℚ) (21315949325642,21389745325739)⟩,⟨powerIntervalFromScaled (211645945695795951/1000000000000000000:ℚ) (1041524026630,1044886271901), powerIntervalFromScaled (31375885860049217/125000000000000000:ℚ) (1335272774718,1339109144938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17578879333534,17624218410883), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697)⟩,⟨powerIntervalFromScaled (13992290377975783/125000000000000000:ℚ) (411834323290,413710392918), powerIntervalFromScaled (147118627024104049/1000000000000000000:ℚ) (613207185834,615651274498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24445158543947,24545135189249), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778)⟩,⟨powerIntervalFromScaled (539509294017195951/1000000000000000000:ℚ) (4070277442291,4075494042901), powerIntervalFromScaled (73258475073036717/125000000000000000:ℚ) (4591853043565,4596948267659)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (21315949325642,21389745325739), powerIntervalFromScaled (24281927929/17131648000:ℚ) (21465944936343,21540949928688)⟩,⟨powerIntervalFromScaled (210739230548419909/1000000000000000000:ℚ) (1035030936169,1038381473429), powerIntervalFromScaled (62601991146725219/250000000000000000:ℚ) (1330632868273,1334462526499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17849648529804,17896935088905)⟩,⟨powerIntervalFromScaled (28498379847849781/250000000000000000:ℚ) (422894302694,424804713306), powerIntervalFromScaled (149457421039280091/1000000000000000000:ℚ) (627458241940,629938509584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24833057919261,24936413583680)⟩,⟨powerIntervalFromScaled (543013641707819909/1000000000000000000:ℚ) (4108844957212,4114055702137), powerIntervalFromScaled (147488582521525219/250000000000000000:ℚ) (4636275739907,4641356582865)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (24281927929/17131648000:ℚ) (21465944936343,21540949928688), powerIntervalFromScaled (1461573097/1027898880:ℚ) (21616512240526,21692735685232)⟩,⟨powerIntervalFromScaled (6553614659197643/31250000000000000:ℚ) (1027716410844,1031053689260), powerIntervalFromScaled (49938264133252781/200000000000000000:ℚ) (1325089469919,1328911078904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17849648529804,17896935088905), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17985876865936,18034150395527)⟩,⟨powerIntervalFromScaled (23233441660847219/200000000000000000:ℚ) (434691417157,436638002071), powerIntervalFromScaled (1186827902809183/7812500000000000:ℚ) (642536858563,645054902856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24833057919261,24936413583680), powerIntervalFromScaled (31254469861/20557977600:ℚ) (25028252555757,25133319157713)⟩,⟨powerIntervalFromScaled (17075842730816393/31250000000000000:ℚ) (4146520145167,4151724671854), powerIntervalFromScaled (118749933582872781/200000000000000000:ℚ) (4679785285556,4684851455220)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1461573097/1027898880:ℚ) (21616512240526,21692735685232), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21919363315605,21998052142518)⟩,⟨powerIntervalFromScaled (192203005414990937/1000000000000000000:ℚ) (905128053453,908231618790), powerIntervalFromScaled (264151785773643821/1000000000000000000:ℚ) (1438333973846,1442313639790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17985876865936,18034150395527), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576)⟩,⟨powerIntervalFromScaled (104623735620556179/1000000000000000000:ℚ) (373226773127,374979561157), powerIntervalFromScaled (170860532044009063/1000000000000000000:ℚ) (762517580917,765319099500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (25028252555757,25133319157713), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542)⟩,⟨powerIntervalFromScaled (533377036938090937/1000000000000000000:ℚ) (4003063219297,4008288777693), powerIntervalFromScaled (617313179476043821/1000000000000000000:ℚ) (4952745163375,4957706341565)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21919363315605,21998052142518), powerIntervalFromScaled (37005069551/25697472000:ℚ) (22224505314505,22305697655004)⟩,⟨powerIntervalFromScaled (189219198059302219/1000000000000000000:ℚ) (884733189896,887795653801), powerIntervalFromScaled (262244808214861673/1000000000000000000:ℚ) (1423233833280,1427193181621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18536423780561,18588733988013)⟩,⟨powerIntervalFromScaled (109451558484238327/1000000000000000000:ℚ) (398575419137,400409759536), powerIntervalFromScaled (176714846462597781/1000000000000000000:ℚ) (800870129843,803756352672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25817343904014,25929398039856)⟩,⟨powerIntervalFromScaled (539396321190702219/1000000000000000000:ℚ) (4069036004730,4074252785204), powerIntervalFromScaled (624614846700061673/1000000000000000000:ℚ) (5038306541233,5043230340697)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (37005069551/25697472000:ℚ) (22224505314505,22305697655004), powerIntervalFromScaled (18618970307/12848736000:ℚ) (22531940986711,22615675165151)⟩,⟨powerIntervalFromScaled (18576260582791549/100000000000000000:ℚ) (861289785481,864304173964), powerIntervalFromScaled (259863356043549447/1000000000000000000:ℚ) (1404446940878,1408380691597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18536423780561,18588733988013), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642)⟩,⟨powerIntervalFromScaled (114757688607350553/1000000000000000000:ℚ) (427030022975,428953168112), powerIntervalFromScaled (18304554756648451/100000000000000000:ℚ) (843001207401,845977460032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25817343904014,25929398039856), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040)⟩,⟨powerIntervalFromScaled (54504646477881549/100000000000000000:ℚ) (4131269621273,4136476724040), powerIntervalFromScaled (631547821832449447/1000000000000000000:ℚ) (5119971448827,5124857640941)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (18618970307/12848736000:ℚ) (22531940986711,22615675165151), powerIntervalFromScaled (12490270559/8565824000:ℚ) (22841673067730,22927987600643)⟩,⟨powerIntervalFromScaled (181831180433178687/1000000000000000000:ℚ) (834867163786,837826273784), powerIntervalFromScaled (257005212376565943/1000000000000000000:ℚ) (1382003119742,1385905819681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642), powerIntervalFromScaled (34528254701/25697472000:ℚ) (19096002065860,19152492248116)⟩,⟨powerIntervalFromScaled (120544322876134057/1000000000000000000:ℚ) (458753164536,460772125997), powerIntervalFromScaled (189854664491421313/1000000000000000000:ℚ) (889064496922,892135745263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26619762560895,26739036186621)⟩,⟨powerIntervalFromScaled (550325591223378687/1000000000000000000:ℚ) (4189683531660,4194880335123), powerIntervalFromScaled (638110070974365943/1000000000000000000:ℚ) (5197647603342,5202496302971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (12490270559/8565824000:ℚ) (22841673067730,22927987600643), powerIntervalFromScaled (1885184137/1284873600:ℚ) (23153704279245,23242637874553)⟩,⟨powerIntervalFromScaled (177422904414058111/1000000000000000000:ℚ) (805548571846,808444945272), powerIntervalFromScaled (126834096926265417/500000000000000000:ℚ) (1355942791964,1359808784574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (19096002065860,19152492248116), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140)⟩,⟨powerIntervalFromScaled (63406812444384583/500000000000000000:ℚ) (493915478837,496036986865), powerIntervalFromScaled (197144195772941889/1000000000000000000:ℚ) (939220481872,942391295158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26619762560895,26739036186621), powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606)⟩,⟨powerIntervalFromScaled (555231853730558111/1000000000000000000:ℚ) (4244201607551,4249387751479), powerIntervalFromScaled (322149796278915417/500000000000000000:ℚ) (5271246941715,5276058590811)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (23153704279245,23242637874553), powerIntervalFromScaled (6361570811/4282912000:ℚ) (23784674912322,23878963517846)⟩,⟨powerIntervalFromScaled (33933643509483271/250000000000000000:ℚ) (545329186420,547594259038), powerIntervalFromScaled (70445903200844103/250000000000000000:ℚ) (1580286035557,1584445953925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175)⟩,⟨powerIntervalFromScaled (26143518415930897/250000000000000000:ℚ) (372968745688,374720691206), powerIntervalFromScaled (60429331610066729/250000000000000000:ℚ) (1263901303999,1267631835129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27848456661399,27978999939165)⟩,⟨powerIntervalFromScaled (130740554527458271/250000000000000000:ℚ) (3889716471391,3894953479332), powerIntervalFromScaled (172946813733819103/250000000000000000:ℚ) (5846563414534,5851036529992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (6361570811/4282912000:ℚ) (23784674912322,23878963517846), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (61543745615987231/500000000000000000:ℚ) (472918699028,474979419867), powerIntervalFromScaled (273165583571275177/1000000000000000000:ℚ) (1510380071037,1514453602714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (119082910660324823/1000000000000000000:ℚ) (450674395377,452669262267), powerIntervalFromScaled (130072285593812769/500000000000000000:ℚ) (1406661324361,1410598110783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27848456661399,27978999939165), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (264732833069837231/500000000000000000:ℚ) (3960375299275,3965605713583), powerIntervalFromScaled (702968210788075177/1000000000000000000:ℚ) (5984712680764,5989092185536)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T30Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T30Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T30Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T30Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T30Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T30Pack4Fast.wy smallRowParametersB9T30Pack4Fast.wz smallRowParametersB9T30Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T31Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(8081458273129/8000000000000:ℚ),(3786586273129/8000000000000:ℚ),(-75139/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (31885837/160609200:ℚ) (285246474941,289895859246)⟩,⟨powerIntervalFromScaled (14262323746937231/500000000000000000:ℚ) (56213602888,56630146996), powerIntervalFromScaled (88712239271846549/125000000000000000:ℚ) (6068349337867,6072669956434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (723704047/6424368000:ℚ) (81998762894,83808871796)⟩,⟨powerIntervalFromScaled (4099938144587231/500000000000000000:ℚ) (9145509263,9237147773), powerIntervalFromScaled (78144624415146549/125000000000000000:ℚ) (5044677770761,5049598703634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (3978399/2141456000:ℚ) (9812917,10449807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71058540064109049/125000000000000000:ℚ) (4392380924948,4397533091888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (285246474941,289895859246), powerIntervalFromScaled (12240313/200761500:ℚ) (21244504262,21847184709)⟩,⟨powerIntervalFromScaled (131230272672565771/250000000000000000:ℚ) (3910957296388,3916192512956), powerIntervalFromScaled (911251794743896209/1000000000000000000:ℚ) (8733904539669,8735589414456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723704047/6424368000:ℚ) (81998762894,83808871796), powerIntervalFromScaled (379754819/3212184000:ℚ) (91189814884,93157817494)⟩,⟨powerIntervalFromScaled (129447506852940771/250000000000000000:ℚ) (3833807023716,3839047954484), powerIntervalFromScaled (890643095998896209/1000000000000000000:ℚ) (8447678190739,8449709024808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (9812917,10449807), powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486)⟩,⟨powerIntervalFromScaled (121511656003140771/250000000000000000:ℚ) (3496298412684,3501537716349), powerIntervalFromScaled (882261227527596209/1000000000000000000:ℚ) (8332124101098,8334290719285)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (21244504262,21847184709), powerIntervalFromScaled (306312941/1606092000:ℚ) (261137256873,265500221953)⟩,⟨powerIntervalFromScaled (213501275334191113/250000000000000000:ℚ) (7946280173960,7948883478956), powerIntervalFromScaled (124403913906065071/125000000000000000:ℚ) (9930613969318,9930712494676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (91189814884,93157817494), powerIntervalFromScaled (3002232961/12848736000:ℚ) (408211055288,414189344908)⟩,⟨powerIntervalFromScaled (209784047260316113/250000000000000000:ℚ) (7745558678944,7748378689079), powerIntervalFromScaled (123529597523290071/125000000000000000:ℚ) (9829115631295,9829357036239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486), powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865)⟩,⟨powerIntervalFromScaled (195338531311391113/250000000000000000:ℚ) (6981038195045,6984614057134), powerIntervalFromScaled (119611353108415071/125000000000000000:ℚ) (9378292111300,9379149899767)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (261137256873,265500221953), powerIntervalFromScaled (1433642201/6424368000:ℚ) (368929009487,374504208269)⟩,⟨powerIntervalFromScaled (958620694717678621/1000000000000000000:ℚ) (9402998002152,9403822797258), powerIntervalFromScaled (993948667297962577/1000000000000000000:ℚ) (9911976930188,9912101802059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (408211055288,414189344908), powerIntervalFromScaled (4497381843/17131648000:ℚ) (527416076221,534517289220)⟩,⟨powerIntervalFromScaled (942619386622578621/1000000000000000000:ℚ) (9175248046003,9176373457813), powerIntervalFromScaled (979241287456462577/1000000000000000000:ℚ) (9699062754189,9699485053162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476)⟩,⟨powerIntervalFromScaled (877969840196978621/1000000000000000000:ℚ) (8273155634856,8275390668122), powerIntervalFromScaled (921902534395262577/1000000000000000000:ℚ) (8882995501561,8884494855231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (368929009487,374504208269), powerIntervalFromScaled (821016319/3212184000:ℚ) (497293777341,504124159771)⟩,⟨powerIntervalFromScaled (96849452749081873/100000000000000000:ℚ) (9544404731435,9545038915535), powerIntervalFromScaled (100352814376793903/100000000000000000:ℚ) (10051359578191,10051433053410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4497381843/17131648000:ℚ) (527416076221,534517289220), powerIntervalFromScaled (7487679607/25697472000:ℚ) (663445225655,671677042462)⟩,⟨powerIntervalFromScaled (95173923922171873/100000000000000000:ℚ) (9304838323672,9305793657670), powerIntervalFromScaled (98767943709453903/100000000000000000:ℚ) (9821042041284,9821294747619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104)⟩,⟨powerIntervalFromScaled (88010222495751873/100000000000000000:ℚ) (8302440577972,8304641709422), powerIntervalFromScaled (92346617565453903/100000000000000000:ℚ) (8904950136202,8906421868397)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (497293777341,504124159771), powerIntervalFromScaled (74016923/256974720:ℚ) (646799053448,654899968319)⟩,⟨powerIntervalFromScaled (243477512993569511/250000000000000000:ℚ) (9622242843478,9622770829686), powerIntervalFromScaled (252186681499715939/250000000000000000:ℚ) (10127477614388,10127660673566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (663445225655,671677042462), powerIntervalFromScaled (968151347/3023232000:ℚ) (816653658692,826005985391)⟩,⟨powerIntervalFromScaled (239199862566769511/250000000000000000:ℚ) (9376987671759,9377847199661), powerIntervalFromScaled (248032895291865939/250000000000000000:ℚ) (9885593148646,9885755233042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423)⟩,⟨powerIntervalFromScaled (219515813840969511/250000000000000000:ℚ) (8274437865373,8276671417345), powerIntervalFromScaled (230229334744965939/250000000000000000:ℚ) (8869171384941,8870688091343)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (646799053448,654899968319), powerIntervalFromScaled (3909236587/12848736000:ℚ) (729641298419,738375183891)⟩,⟨powerIntervalFromScaled (61484687933293051/62500000000000000:ℚ) (9764252247564,9764584180829), powerIntervalFromScaled (25049368707015857/25000000000000000:ℚ) (10028736498070,10028777562295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (816653658692,826005985391), powerIntervalFromScaled (34400359483/102789888000:ℚ) (899803532568,909707065852)⟩,⟨powerIntervalFromScaled (60413863671036801/62500000000000000:ℚ) (9517534175698,9518204811090), powerIntervalFromScaled (24624732193905857/25000000000000000:ℚ) (9782102195067,9782409276548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1719147005551,1732961303085)⟩,⟨powerIntervalFromScaled (55268524688330551/62500000000000000:ℚ) (8360135437484,8362269348634), powerIntervalFromScaled (22666405181818357/25000000000000000:ℚ) (8669819471073,8671582980562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (729641298419,738375183891), powerIntervalFromScaled (257351689/803046000:ℚ) (817957086370,827318342658)⟩,⟨powerIntervalFromScaled (3072213454022781/3125000000000000:ℚ) (9754903845682,9755248775841), powerIntervalFromScaled (1001311544693015623/1000000000000000000:ℚ) (10019082698804,10019109954687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34400359483/102789888000:ℚ) (899803532568,909707065852), powerIntervalFromScaled (747574441/2141456000:ℚ) (987369338049,997815356592)⟩,⟨powerIntervalFromScaled (1509466568584203/1562500000000000:ℚ) (9509457535662,9510139106346), powerIntervalFromScaled (984295321278115623/1000000000000000000:ℚ) (9772064918837,9772385980535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1719147005551,1732961303085), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435)⟩,⟨powerIntervalFromScaled (5500741266934937/6250000000000000:ℚ) (8302665626078,8304866496431), powerIntervalFromScaled (902360973979815623/1000000000000000000:ℚ) (8610056752420,8611892985545)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (817957086370,827318342658), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1011235702082,1021823278716)⟩,⟨powerIntervalFromScaled (485673855233073787/500000000000000000:ℚ) (9585389239076,9585967618375), powerIntervalFromScaled (251519164003710907/250000000000000000:ℚ) (10088509657889,10088636514005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (987369338049,997815356592), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1175897318091,1187394392139)⟩,⟨powerIntervalFromScaled (477395299561923787/500000000000000000:ℚ) (9348324222914,9349221907522), powerIntervalFromScaled (247283857711735907/250000000000000000:ℚ) (9842137731657,9842360888414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029)⟩,⟨powerIntervalFromScaled (430774157067423787/500000000000000000:ℚ) (8048722601983,8051212513792), powerIntervalFromScaled (225893260366260907/250000000000000000:ℚ) (8626908005910,8628723792786)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1011235702082,1021823278716), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1227066144178,1238823636242)⟩,⟨powerIntervalFromScaled (120422527535742291/125000000000000000:ℚ) (9471078285189,9471811685562), powerIntervalFromScaled (998200793644173797/1000000000000000000:ℚ) (9973803151320,9973840430539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1175897318091,1187394392139), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1382523061799,1395013527817)⟩,⟨powerIntervalFromScaled (118470153891054791/125000000000000000:ℚ) (9248242010898,9249271941465), powerIntervalFromScaled (981734632043273797/1000000000000000000:ℚ) (9735056015626,9735428497541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2104854873878,2119817242029), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141)⟩,⟨powerIntervalFromScaled (105890446887004791/125000000000000000:ℚ) (7853183565034,7855888288600), powerIntervalFromScaled (888838876464573797/1000000000000000000:ℚ) (8422762747184,8424823049935)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1227066144178,1238823636242), powerIntervalFromScaled (144618763/321218400:ℚ) (1727958474301,1741803100069)⟩,⟨powerIntervalFromScaled (115583152900786419/125000000000000000:ℚ) (8921797120388,8923247604880), powerIntervalFromScaled (124169802225232871/125000000000000000:ℚ) (9903404190672,9903541164781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1382523061799,1395013527817), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1851126972379,1865374537382)⟩,⟨powerIntervalFromScaled (114038509934373919/125000000000000000:ℚ) (8748655235585,8750321915810), powerIntervalFromScaled (122226590754970371/125000000000000000:ℚ) (9678459262590,9678909992668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333)⟩,⟨powerIntervalFromScaled (99577372447486419/125000000000000000:ℚ) (7180581595926,7183971170921), powerIntervalFromScaled (109685646737107871/125000000000000000:ℚ) (8266504033034,8268746746008)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1727958474301,1741803100069), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (477447076285062769/500000000000000000:ℚ) (9349801110740,9350696832372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1851126972379,1865374537382), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (471288651381162769/500000000000000000:ℚ) (9174651369196,9175777558105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (413555128638212769/500000000000000000:ℚ) (7584398202821,7587386856619)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (674132563/803046000:ℚ) (6804727547547,6816645239412)⟩,⟨powerIntervalFromScaled (1115063690147/2500000000000:ℚ) (3084962744249,3090136722819), powerIntervalFromScaled (440104187760476213/500000000000000000:ℚ) (8303899236004,8306098674985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (306420629/377904000:ℚ) (6304640449383,6317873979072)⟩,⟨powerIntervalFromScaled (77484781577/156250000000:ℚ) (3600045414459,3605289962540), powerIntervalFromScaled (440104187760476213/500000000000000000:ℚ) (8303899236004,8306098674985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080)⟩,⟨powerIntervalFromScaled (70986661273/250000000000:ℚ) (1597986674693,1602167758863), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6804727547547,6816645239412), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (173588030428308887/250000000000000000:ℚ) (5878164842654,5882616950922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6304640449383,6317873979072), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (87026612879184377/1000000000000000000:ℚ) (285413787561,286863804577), powerIntervalFromScaled (186090207882408887/250000000000000000:ℚ) (6504848272662,6508835426630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132933967412958887/250000000000000000:ℚ) (3985134379523,3990362056789)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (588930576881696209/1000000000000000000:ℚ) (4624561326250,4629646020660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (158660881300284229/250000000000000000:ℚ) (5156569042731,5161437777587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (681043652270796209/1000000000000000000:ℚ) (5714774881963,5719332967010)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23885847826114,23981002304976)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (83943916230121549/125000000000000000:ℚ) (5599122253872,5603751342663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20504549067520,20571890141237)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (41330014183384049/125000000000000000:ℚ) (1994725711940,1999312988407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683)⟩,⟨powerIntervalFromScaled (78002734630590937/1000000000000000000:ℚ) (243345828280,244637701088), powerIntervalFromScaled (90323291113959049/125000000000000000:ℚ) (6229537897420,6233740417186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23885847826114,23981002304976), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (66602391305587231/500000000000000000:ℚ) (530587699951,532812347724), powerIntervalFromScaled (913945181284661673/1000000000000000000:ℚ) (8771532277712,8773170669767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20504549067520,20571890141237), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (484142554067861673/1000000000000000000:ℚ) (3476365482487,3481603280101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (91901896187837231/500000000000000000:ℚ) (848092584603,851079510301), powerIntervalFromScaled (913945181284661673/1000000000000000000:ℚ) (8771532277712,8773170669767)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T31Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T31Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (322836769/535364000:ℚ) (3286505940733,3303171200443)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (49037531/100380750:ℚ) (2067911511600,2082778899645)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54191120964221549/125000000000000000:ℚ) (2959872281893,2965011340337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3286505940733,3303171200443), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4218934732571,4235517012216)⟩,⟨powerIntervalFromScaled (25888526984890771/250000000000000000:ℚ) (367681729239,369416355134), powerIntervalFromScaled (199028292210447427/500000000000000000:ℚ) (2613793119552,2618795252655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2067911511600,2082778899645), powerIntervalFromScaled (120138137/214145600:ℚ) (2803740548285,2819993486234)⟩,⟨powerIntervalFromScaled (61276615134440771/250000000000000000:ℚ) (1289796859066,1293566439825), powerIntervalFromScaled (259958013667097427/500000000000000000:ℚ) (3856757568783,3861997028854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495)⟩,⟨powerIntervalFromScaled (79489904977915771/250000000000000000:ℚ) (1884276179004,1888762752797), powerIntervalFromScaled (295780417888147427/500000000000000000:ℚ) (4654677081624,4659751789517)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4218934732571,4235517012216), powerIntervalFromScaled (120138137/160609200:ℚ) (5279624591751,5294975297384)⟩,⟨powerIntervalFromScaled (97660289535629513/500000000000000000:ℚ) (926592208276,929738321560), powerIntervalFromScaled (460368735562196209/1000000000000000000:ℚ) (3230523200952,3235728730673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2803740548285,2819993486234), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (178413819129079513/500000000000000000:ℚ) (2228956687979,2233729214827), powerIntervalFromScaled (601888153990796209/1000000000000000000:ℚ) (4773512642342,4778545252441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (212883897207529513/500000000000000000:ℚ) (2883004516576,2888118398319), powerIntervalFromScaled (674605011741596209/1000000000000000000:ℚ) (5636246818508,5640853482448)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5279624591751,5294975297384), powerIntervalFromScaled (3281307341/4282912000:ℚ) (5565152501594,5579997343671)⟩,⟨powerIntervalFromScaled (80638847291241113/250000000000000000:ℚ) (1924078139057,1928602039161), powerIntervalFromScaled (7735718483691247/20000000000000000:ℚ) (2506692720119,2511639618817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (1674528707/2569747200:ℚ) (3897667882846,3914396446671)⟩,⟨powerIntervalFromScaled (122278869716241113/250000000000000000:ℚ) (3528500080366,3533741475331), powerIntervalFromScaled (10968677986459247/20000000000000000:ℚ) (4168722275538,4173922909129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3226061704235,3242694058693)⟩,⟨powerIntervalFromScaled (139071429415691113/250000000000000000:ℚ) (4255940870656,4261124588305), powerIntervalFromScaled (12346838414245247/20000000000000000:ℚ) (4953081053366,4958042088910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (3281307341/4282912000:ℚ) (5565152501594,5579997343671), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5858902316872,5873157370979)⟩,⟨powerIntervalFromScaled (325813090255118721/1000000000000000000:ℚ) (1952449139654,1956998927805), powerIntervalFromScaled (97055235235712687/250000000000000000:ℚ) (2520250901803,2525205147791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1674528707/2569747200:ℚ) (3897667882846,3914396446671), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4140150871398,4156779648993)⟩,⟨powerIntervalFromScaled (497450862453718721/1000000000000000000:ℚ) (3616429093812,3621674077367), powerIntervalFromScaled (138742350704412687/250000000000000000:ℚ) (4241279680208,4246466420858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3226061704235,3242694058693), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077)⟩,⟨powerIntervalFromScaled (562527146445318721/1000000000000000000:ℚ) (4325673667786,4330842026446), powerIntervalFromScaled (155532505169687687/250000000000000000:ℚ) (5009137649860,5014074426458)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5858902316872,5873157370979), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6160912577468,6174491614268)⟩,⟨powerIntervalFromScaled (65153664193478619/200000000000000000:ℚ) (1952058366852,1956607802443), powerIntervalFromScaled (386369659146096449/1000000000000000000:ℚ) (2502764098532,2507708848766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4140150871398,4156779648993), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4390637604396,4407095557339)⟩,⟨powerIntervalFromScaled (100501585332058619/200000000000000000:ℚ) (3670105049401,3675350721325), powerIntervalFromScaled (558244803693496449/1000000000000000000:ℚ) (4277790626202,4282969705194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091)⟩,⟨powerIntervalFromScaled (113032555117018619/200000000000000000:ℚ) (4355226905323,4360388270059), powerIntervalFromScaled (623332133581296449/1000000000000000000:ℚ) (5023242390860,5028172922430)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6160912577468,6174491614268), powerIntervalFromScaled (20852199361/25697472000:ℚ) (6315027224591,6328235205780)⟩,⟨powerIntervalFromScaled (338029951840240109/1000000000000000000:ℚ) (2059995284583,2064637938160), powerIntervalFromScaled (369017693256877007/1000000000000000000:ℚ) (2340732809508,2345581122892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4390637604396,4407095557339), powerIntervalFromScaled (1193976159/1713164800:ℚ) (4518895804250,4535240919504)⟩,⟨powerIntervalFromScaled (517329380467840109/1000000000000000000:ℚ) (3828839921527,3834081144865), powerIntervalFromScaled (546045190564077007/1000000000000000000:ℚ) (4142300863770,4147506111176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3905311635551,3922038078430)⟩,⟨powerIntervalFromScaled (578649664575240109/1000000000000000000:ℚ) (4507437635591,4512558495914), powerIntervalFromScaled (608729698654477007/1000000000000000000:ℚ) (4852752979669,4857755170287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (20852199361/25697472000:ℚ) (6315027224591,6328235205780), powerIntervalFromScaled (878544601/1070728000:ℚ) (6471221117100,6484035636341)⟩,⟨powerIntervalFromScaled (83839699011704523/250000000000000000:ℚ) (2036326744671,2040949662805), powerIntervalFromScaled (45731629901952571/125000000000000000:ℚ) (2311550143393,2316379419562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1193976159/1713164800:ℚ) (4518895804250,4535240919504), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4649170941872,4665384522001)⟩,⟨powerIntervalFromScaled (129305976870204523/250000000000000000:ℚ) (3827702902682,3832944191701), powerIntervalFromScaled (68183272656215071/125000000000000000:ℚ) (4135904399199,4141110727541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3905311635551,3922038078430), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770)⟩,⟨powerIntervalFromScaled (144281630150979523/250000000000000000:ℚ) (4490165726443,4495291555933), powerIntervalFromScaled (75853074764952571/125000000000000000:ℚ) (4830646603352,4835657467022)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6471221117100,6484035636341), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6629498878538,6641897250744)⟩,⟨powerIntervalFromScaled (331881390470178621/1000000000000000000:ℚ) (2005642999515,2010239748073), powerIntervalFromScaled (5654423581387107/15625000000000000:ℚ) (2275104412003,2279909174421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4649170941872,4665384522001), powerIntervalFromScaled (18375384511/25697472000:ℚ) (4781468235378,4797531275767)⟩,⟨powerIntervalFromScaled (516317987967878621/1000000000000000000:ℚ) (3817941279152,3823183112245), powerIntervalFromScaled (8501376980180857/15625000000000000:ℚ) (4120693147879,4125901990116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566)⟩,⟨powerIntervalFromScaled (574719426587978621/1000000000000000000:ℚ) (4462912564560,4468046042219), powerIntervalFromScaled (9438074343362107/15625000000000000:ℚ) (4798354199237,4803377473101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6629498878538,6641897250744), powerIntervalFromScaled (431016251/513949440:ℚ) (6789865091779,6801824355086)⟩,⟨powerIntervalFromScaled (327601942262084417/1000000000000000000:ℚ) (1968083340909,1972647143169), powerIntervalFromScaled (357112505131462577/1000000000000000000:ℚ) (2231549140433,2236323514044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18375384511/25697472000:ℚ) (4781468235378,4797531275767), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4915792849570,4931686040944)⟩,⟨powerIntervalFromScaled (514615773676284417/1000000000000000000:ℚ) (3799620430934,3804863189086), powerIntervalFromScaled (541915569447462577/1000000000000000000:ℚ) (4096747728954,4101960366340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265)⟩,⟨powerIntervalFromScaled (571432143544184417/1000000000000000000:ℚ) (4425778022968,4430921539973), powerIntervalFromScaled (600370299062662577/1000000000000000000:ℚ) (4755988011458,4761027097148)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6789865091779,6801824355086), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6952324299816,6963821217531)⟩,⟨powerIntervalFromScaled (32252482171481873/100000000000000000:ℚ) (1923812547181,1928336202131), powerIntervalFromScaled (87886503094327863/250000000000000000:ℚ) (2181062451764,2185800081881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4915792849570,4931686040944), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5052149897149,5067853628034)⟩,⟨powerIntervalFromScaled (51212158066451873/100000000000000000:ℚ) (3772825509562,3778069393813), powerIntervalFromScaled (134738309149552863/250000000000000000:ℚ) (4064168175884,4069385656419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689)⟩,⟨powerIntervalFromScaled (56726860319901873/100000000000000000:ℚ) (4378884776853,4384040336856), powerIntervalFromScaled (148957383481852863/250000000000000000:ℚ) (4703682729162,4708740594080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6952324299816,6963821217531), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7116881006538,7127892069041)⟩,⟨powerIntervalFromScaled (158327287485056591/500000000000000000:ℚ) (1873021395143,1877497197798), powerIntervalFromScaled (34518861473503903/100000000000000000:ℚ) (2123847556569,2128541529831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5052149897149,5067853628034), powerIntervalFromScaled (190739977/256974720:ℚ) (5190544439879,5206038799017)⟩,⟨powerIntervalFromScaled (254419950986256591/500000000000000000:ℚ) (3737661395274,3742906345631), powerIntervalFromScaled (53520605500173903/100000000000000000:ℚ) (4023073923176,4028296981582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4500020632754,4516383402689), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280)⟩,⟨powerIntervalFromScaled (281116460223106591/500000000000000000:ℚ) (4322378435668,4327547556374), powerIntervalFromScaled (59041898144123903/100000000000000000:ℚ) (4641595630696,4646674710658)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7116881006538,7127892069041), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7283539677477,7294041104103)⟩,⟨powerIntervalFromScaled (77498984598969511/250000000000000000:ℚ) (1815927356128,1820347020111), powerIntervalFromScaled (338045511326579907/1000000000000000000:ℚ) (2060133404857,2064776172459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5190544439879,5206038799017), powerIntervalFromScaled (6435622921/8565824000:ℚ) (5330981489718,5346246268435)⟩,⟨powerIntervalFromScaled (126193855490669511/250000000000000000:ℚ) (3694252726837,3699498342644), powerIntervalFromScaled (530679167992479907/1000000000000000000:ℚ) (3973603861764,3978832841043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192)⟩,⟨powerIntervalFromScaled (139082351871744511/250000000000000000:ℚ) (4256427762308,4261611378329), powerIntervalFromScaled (584143383479379907/1000000000000000000:ℚ) (4569906809999,4575008913280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7283539677477,7294041104103), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7452304740537,7462272481416)⟩,⟨powerIntervalFromScaled (151276927471604619/500000000000000000:ℚ) (1752775499210,1757130081898), powerIntervalFromScaled (82530533996315939/250000000000000000:ℚ) (1990175520312,1994758823795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435622921/8565824000:ℚ) (5330981489718,5346246268435), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5473466009906,5488480704433)⟩,⟨powerIntervalFromScaled (249966516320754619/500000000000000000:ℚ) (3642744005621,3647989467461), powerIntervalFromScaled (131344488690290939/250000000000000000:ℚ) (3915916465304,3921151239933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4814683796818,4830706413192), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258)⟩,⟨powerIntervalFromScaled (274781294979504619/500000000000000000:ℚ) (4181224983859,4186423350925), powerIntervalFromScaled (144251931012790939/250000000000000000:ℚ) (4488819490027,4493945702861)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7452304740537,7462272481416), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7796171570710,7804998722705)⟩,⟨powerIntervalFromScaled (17318290815705551/62500000000000000:ℚ) (1542111881969,1546225186007), powerIntervalFromScaled (329045200481215623/1000000000000000000:ℚ) (1980725576611,1985300581467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5473466009906,5488480704433), powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782)⟩,⟨powerIntervalFromScaled (29980477065224301/62500000000000000:ℚ) (3429868595416,3435102245212), powerIntervalFromScaled (526929073544315623/1000000000000000000:ℚ) (3932768241567,3938001447646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (32825669410674301/62500000000000000:ℚ) (3914100834195,3919335771665), powerIntervalFromScaled (576638272288215623/1000000000000000000:ℚ) (4484633566145,4489760967256)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7796171570710,7804998722705), powerIntervalFromScaled (397992053/428291200:ℚ) (8509372748582,8515618477025)⟩,⟨powerIntervalFromScaled (110984095317623787/500000000000000000:ℚ) (1116331973521,1119825028913), powerIntervalFromScaled (319707206781373797/1000000000000000000:ℚ) (1899380528395,1903881406884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6371642069541,6384709435896)⟩,⟨powerIntervalFromScaled (217529547374073787/500000000000000000:ℚ) (2975101531451,2980245237882), powerIntervalFromScaled (522864656153673797/1000000000000000000:ℚ) (3888659517113,3893896609884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716)⟩,⟨powerIntervalFromScaled (235664475583073787/500000000000000000:ℚ) (3343159115268,3348382620983), powerIntervalFromScaled (568472813584273797/1000000000000000000:ℚ) (4392431493952,4397583648068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8509372748582,8515618477025), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9256755526973,9260005701691)⟩,⟨powerIntervalFromScaled (21605620380511419/125000000000000000:ℚ) (775451744695,778282130410), powerIntervalFromScaled (33140969670182871/125000000000000000:ℚ) (1446081372069,1450071374378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6371642069541,6384709435896), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7011981168430,7023303966756)⟩,⟨powerIntervalFromScaled (49564392067198919/125000000000000000:ℚ) (2599062622379,2604057535545), powerIntervalFromScaled (59862603158195371/125000000000000000:ℚ) (3421676944130,3426909770458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6008081133946,6022010871716), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564)⟩,⟨powerIntervalFromScaled (52765858769598919/125000000000000000:ℚ) (2847163471055,2852264619723), powerIntervalFromScaled (64407114853132871/125000000000000000:ℚ) (3806517801144,3811760225773)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9256755526973,9260005701691), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (15154947201967907/500000000000000000:ℚ) (61410690042,61857950239), powerIntervalFromScaled (101007223651462769/500000000000000000:ℚ) (973207521791,976443616110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7011981168430,7023303966756), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (213245941578612769/500000000000000000:ℚ) (2890149141293,2895265485097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (226088460585012769/500000000000000000:ℚ) (3147132039589,3152320665123)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3196156732273/10000000000000:ℚ) (1898588468437,1903088601068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (429021187/401523000:ℚ) (11561191757257,11568852599727)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15436033061295,15466661960584)⟩,⟨powerIntervalFromScaled (57223902230444511/250000000000000000:ℚ) (1167439747874,1171018025299), powerIntervalFromScaled (365561870593315623/1000000000000000000:ℚ) (2308870920411,2313698422569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11561191757257,11568852599727), powerIntervalFromScaled (473147337/428291200:ℚ) (12437508061321,12449902425833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63885917118215623/1000000000000000000:ℚ) (181939931062,182981619574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561), powerIntervalFromScaled (1172335571/1027898880:ℚ) (13336823195703,13354370140770)⟩,⟨powerIntervalFromScaled (2264319468969511/250000000000000000:ℚ) (10571093784,10674813087), powerIntervalFromScaled (154332688611915623/1000000000000000000:ℚ) (657492439380,660047452706)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15436033061295,15466661960584), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16458866559448,16496357191294)⟩,⟨powerIntervalFromScaled (284294421674078621/1000000000000000000:ℚ) (1600838380463,1605022848360), powerIntervalFromScaled (43467676384603903/100000000000000000:ℚ) (2971293922404,2976436477188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12437508061321,12449902425833), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13348720247956,13366337265974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12167477131403903/100000000000000000:ℚ) (465033125237,467070675756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/1027898880:ℚ) (13336823195703,13354370140770), powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497)⟩,⟨powerIntervalFromScaled (74373435114878621/1000000000000000000:ℚ) (227030142449,228257969895), powerIntervalFromScaled (23484806966633903/100000000000000000:ℚ) (1211923258726,1215573107322)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16458866559448,16496357191294), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16983679033947,17024805033679)⟩,⟨powerIntervalFromScaled (361360128363040109/1000000000000000000:ℚ) (2270316766171,2275118246795), powerIntervalFromScaled (55557033130327571/125000000000000000:ℚ) (3069165949793,3074335923576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13348720247956,13366337265974), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13817479621488,13837895935929)⟩,⟨powerIntervalFromScaled (50345497213840109/1000000000000000000:ℚ) (128602258352,129402522061), powerIntervalFromScaled (15720669408452571/125000000000000000:ℚ) (487979605139,490084060119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497), powerIntervalFromScaled (61962960739/51394944000:ℚ) (15060998428993,15089188392789)⟩,⟨powerIntervalFromScaled (162834823888040109/1000000000000000000:ℚ) (710909870160,713593034024), powerIntervalFromScaled (31361825119202571/125000000000000000:ℚ) (1334401240729,1338236351962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16983679033947,17024805033679), powerIntervalFromScaled (331943657/256974720:ℚ) (17517454588645,17562354532997)⟩,⟨powerIntervalFromScaled (77241077157778619/200000000000000000:ℚ) (2501214252913,2506158153158), powerIntervalFromScaled (473115344132996449/1000000000000000000:ℚ) (3361631879361,3366857812072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13817479621488,13837895935929), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14295043060772,14318386371162)⟩,⟨powerIntervalFromScaled (13917088908598619/200000000000000000:ℚ) (206057296656,207200313801), powerIntervalFromScaled (148718527949496449/1000000000000000000:ℚ) (622944833889,625413693935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (15060998428993,15089188392789), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990)⟩,⟨powerIntervalFromScaled (38787465058698619/200000000000000000:ℚ) (917049197908,920176482917), powerIntervalFromScaled (286201348332296449/1000000000000000000:ℚ) (1616503130807,1620706057005)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17517454588645,17562354532997), powerIntervalFromScaled (5610017971/4282912000:ℚ) (18060217319907,18109031447813)⟩,⟨powerIntervalFromScaled (409494286217518721/1000000000000000000:ℚ) (2723905699305,2728958098322), powerIntervalFromScaled (125064833970887687/250000000000000000:ℚ) (3646207779084,3651453283664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14295043060772,14318386371162), powerIntervalFromScaled (614351017/513949440:ℚ) (14781436558436,14807836331335)⟩,⟨powerIntervalFromScaled (87253133430218721/1000000000000000000:ℚ) (286496554370,287950518663), powerIntervalFromScaled (42534956058937687/250000000000000000:ℚ) (757837049781,760628045185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16273966899157,16310194938490)⟩,⟨powerIntervalFromScaled (223859010143618721/1000000000000000000:ℚ) (1130210449682,1133726971431), powerIntervalFromScaled (80093921237812687/250000000000000000:ℚ) (1905168155565,1909674469802)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (18060217319907,18109031447813), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18334976332212,18385800656764)⟩,⟨powerIntervalFromScaled (111949073370666529/250000000000000000:ℚ) (3102819551672,3107997918491), powerIntervalFromScaled (9958968980721247/20000000000000000:ℚ) (3621699500725,3626944601860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14781436558436,14807836331335), powerIntervalFromScaled (30950421913/25697472000:ℚ) (15027952613523,15055929714987)⟩,⟨powerIntervalFromScaled (29979554333891529/250000000000000000:ℚ) (455286509477,457295156909), powerIntervalFromScaled (3299227097167247/20000000000000000:ℚ) (724473485520,727188258616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16273966899157,16310194938490), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16585198389576,16623557179912)⟩,⟨powerIntervalFromScaled (67292812851916529/250000000000000000:ℚ) (1478317758519,1482350137402), powerIntervalFromScaled (6434482027017247/20000000000000000:ℚ) (1916859411497,1921376629765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18334976332212,18385800656764), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (114668189188316113/250000000000000000:ℚ) (3213202384690,3218404658407), powerIntervalFromScaled (254962892945282809/500000000000000000:ℚ) (3749285519146,3754530169023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (15027952613523,15055929714987), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (31992596221091113/250000000000000000:ℚ) (500491732835,502632014666), powerIntervalFromScaled (87033492300832809/500000000000000000:ℚ) (783450511747,786298595012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16585198389576,16623557179912), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (70923740622416113/250000000000000000:ℚ) (1595923916763,1600102548818), powerIntervalFromScaled (168728579359232809/500000000000000000:ℚ) (2054912668526,2059551116936)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18891264415147,18946216365097)⟩,⟨powerIntervalFromScaled (234572917770259183/500000000000000000:ℚ) (3320627291664,3325847640097), powerIntervalFromScaled (521503845328996209/1000000000000000000:ℚ) (3873926330185,3879164562767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15527639232615,15558870271055)⟩,⟨powerIntervalFromScaled (67807654429009183/500000000000000000:ℚ) (544631369738,546894541729), powerIntervalFromScaled (182769235924796209/1000000000000000000:ℚ) (841148251700,844120609093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17217285607863,17260053919833)⟩,⟨powerIntervalFromScaled (148955175991509183/500000000000000000:ℚ) (1713728544362,1718041270548), powerIntervalFromScaled (352887600802596209/1000000000000000000:ℚ) (2193197171967,2197943784255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18891264415147,18946216365097), powerIntervalFromScaled (1017399767/755808000:ℚ) (19172799342721,19229869127618)⟩,⟨powerIntervalFromScaled (239606067498997831/500000000000000000:ℚ) (3424917332965,3430150488372), powerIntervalFromScaled (106535786828260161/200000000000000000:ℚ) (3995433751327,4000660225404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15527639232615,15558870271055), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15780816097385,15813724175141)⟩,⟨powerIntervalFromScaled (71424808372397831/500000000000000000:ℚ) (587461102306,589838622436), powerIntervalFromScaled (38212887778720161/200000000000000000:ℚ) (897328559360,900416484801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17217285607863,17260053919833), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846)⟩,⟨powerIntervalFromScaled (155907127134797831/500000000000000000:ℚ) (1831463347086,1835898537328), powerIntervalFromScaled (73602395432820161/200000000000000000:ℚ) (2331446221693,2336288533588)⟩⟩])

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (69/128:ℚ) (2568065322165,2583983137280)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19172799342721,19229869127618), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19314415801323,19372558097667)⟩,⟨powerIntervalFromScaled (3113729624151073/6250000000000000:ℚ) (3624330281794,3629575437530), powerIntervalFromScaled (529121001857342527/1000000000000000000:ℚ) (3956620585553,3961851395710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15780816097385,15813724175141), powerIntervalFromScaled (63530941267/51394944000:ℚ) (15908239287553,15941998496418)⟩,⟨powerIntervalFromScaled (993740095816073/6250000000000000:ℚ) (686644541751,689270229800), powerIntervalFromScaled (186065041732442527/1000000000000000000:ℚ) (863333086124,866351700698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846), powerIntervalFromScaled (266813542027/205579776000:ℚ) (17699792729375,17745999112049)⟩,⟨powerIntervalFromScaled (1046037441658349/3125000000000000:ℚ) (2030785107522,2035403348380), powerIntervalFromScaled (366465103295542527/1000000000000000000:ℚ) (2317185299005,2322018291970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2568065322165,2583983137280), powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165)⟩ ![
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19314415801323,19372558097667), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19456598738882,19515822642851)⟩,⟨powerIntervalFromScaled (100605998799648423/200000000000000000:ℚ) (3675660402294,3680906081304), powerIntervalFromScaled (106858821193975023/200000000000000000:ℚ) (4013092669493,4018316992653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63530941267/51394944000:ℚ) (15908239287553,15941998496418), powerIntervalFromScaled (125027083/100774400:ℚ) (16036219501310,16070838284459)⟩,⟨powerIntervalFromScaled (32482468524248423/200000000000000000:ℚ) (708224749390,710901612128), powerIntervalFromScaled (37959134026135023/200000000000000000:ℚ) (888662115194,891732548726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (266813542027/205579776000:ℚ) (17699792729375,17745999112049), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17862239822076,17909617404731)⟩,⟨powerIntervalFromScaled (68313537360688423/200000000000000000:ℚ) (2091474031255,2096142332485), powerIntervalFromScaled (74734716431575023/200000000000000000:ℚ) (2383874803925,2388750312375)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165), powerIntervalFromScaled (71/128:ℚ) (2734679493156,2750843923110)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19456598738882,19515822642851), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19599348515980,19659663148834)⟩,⟨powerIntervalFromScaled (50775995552300841/100000000000000000:ℚ) (3726112059430,3731357257319), powerIntervalFromScaled (5393642228822357/10000000000000000:ℚ) (4068683303993,4073900135470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (16036219501310,16070838284459), powerIntervalFromScaled (63996683393/51394944000:ℚ) (16164757126018,16200243953201)⟩,⟨powerIntervalFromScaled (16572203176580841/100000000000000000:ℚ) (729344772133,732070808610), powerIntervalFromScaled (1934223033189357/10000000000000000:ℚ) (913504003624,916624257956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17862239822076,17909617404731), powerIntervalFromScaled (269044330153/205579776000:ℚ) (18025493674696,18074055119286)⟩,⟨powerIntervalFromScaled (34832406384240841/100000000000000000:ℚ) (2152006181355,2156721911627), powerIntervalFromScaled (3808034199274357/10000000000000000:ℚ) (2450417223734,2455332502267)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2734679493156,2750843923110), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19599348515980,19659663148834), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19742665492224,19804080000246)⟩,⟨powerIntervalFromScaled (512386228850994803/1000000000000000000:ℚ) (3775665784391,3780909562089), powerIntervalFromScaled (136082732065222759/250000000000000000:ℚ) (4123371966166,4128580371481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63996683393/51394944000:ℚ) (16164757126018,16200243953201), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16293852547890,16330215915370)⟩,⟨powerIntervalFromScaled (168927089854794803/1000000000000000000:ℚ) (749981549234,752754790295), powerIntervalFromScaled (49236129943322759/250000000000000000:ℚ) (937835144540,941003260102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (18025493674696,18074055119286), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837)⟩,⟨powerIntervalFromScaled (355000744722594803/1000000000000000000:ℚ) (2212353383529,2217113980671), powerIntervalFromScaled (96963555479997759/250000000000000000:ℚ) (2516783923374,2521736300496)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (73/128:ℚ) (2907022271543,2923393184547)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19742665492224,19804080000246), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19886550026252,19949073580695)⟩,⟨powerIntervalFromScaled (516908423194219357/1000000000000000000:ℚ) (3824302554093,3829544036664), powerIntervalFromScaled (137298450732385317/250000000000000000:ℚ) (4177138572992,4182337686720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16293852547890,16330215915370), powerIntervalFromScaled (21487475173/17131648000:ℚ) (16423506152006,16460754582494)⟩,⟨powerIntervalFromScaled (172027128760819357/1000000000000000000:ℚ) (770112988171,772931496210), powerIntervalFromScaled (50090475777360317/250000000000000000:ℚ) (961632825625,964846881003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18354424205775,18405391536251)⟩,⟨powerIntervalFromScaled (361597366400719357/1000000000000000000:ℚ) (2272488178000,2277291148847), powerIntervalFromScaled (98706399621285317/250000000000000000:ℚ) (2582946947612,2587933825560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2907022271543,2923393184547), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19886550026252,19949073580695), powerIntervalFromScaled (35290205267/25697472000:ℚ) (20031002475738,20094644272769)⟩,⟨powerIntervalFromScaled (260663076221163413/500000000000000000:ℚ) (3872003784516,3877242159950), powerIntervalFromScaled (553952432737267433/1000000000000000000:ℚ) (4229963474847,4235152499434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21487475173/17131648000:ℚ) (16423506152006,16460754582494), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16553718322315,16591860364910)⟩,⟨powerIntervalFromScaled (87510882508863413/500000000000000000:ℚ) (789717923492,792579792073), powerIntervalFromScaled (203674041951367433/1000000000000000000:ℚ) (984875194141,988133305534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18354424205775,18405391536251), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18520102151951,18572291594158)⟩,⟨powerIntervalFromScaled (184056785197313413/500000000000000000:ℚ) (2332383788359,2337226708549), powerIntervalFromScaled (401717164876167433/1000000000000000000:ℚ) (2648878992789,2653897847291)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (75/128:ℚ) (3085125576842,3101661028552)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (20031002475738,20094644272769), powerIntervalFromScaled (23604427199/17131648000:ℚ) (20176023197398,20240792458047)⟩,⟨powerIntervalFromScaled (65704879380627439/125000000000000000:ℚ) (3918751324441,3923985842421), powerIntervalFromScaled (279303204215650169/500000000000000000:ℚ) (4281827449415,4287005653974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16553718322315,16591860364910), powerIntervalFromScaled (12985633529/10278988800:ℚ) (16684489441646,16723533671768)⟩,⟨powerIntervalFromScaled (22238827462839939/125000000000000000:ℚ) (808776079849,811679433218), powerIntervalFromScaled (103440264901700169/500000000000000000:ℚ) (1007541225286,1010841545878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18520102151951,18572291594158), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18686589393514,18740013784962)⟩,⟨powerIntervalFromScaled (46818625333289939/125000000000000000:ℚ) (2392014092838,2396894606547), powerIntervalFromScaled (204264270561400169/500000000000000000:ℚ) (2714553380669,2719601760660)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3085125576842,3101661028552), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (20176023197398,20240792458047), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20321612546998,20387518517099)⟩,⟨powerIntervalFromScaled (529846693900113803/1000000000000000000:ℚ) (3964527449587,3969757420241), powerIntervalFromScaled (281577662767502251/500000000000000000:ℚ) (4332711695961,4337878415056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12985633529/10278988800:ℚ) (16684489441646,16723533671768), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16815819891711,16855774911044)⟩,⟨powerIntervalFromScaled (180693318324913803/1000000000000000000:ℚ) (827268038748,830211031240), powerIntervalFromScaled (104990482464752251/500000000000000000:ℚ) (1029610693562,1032951412803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18686589393514,18740013784962), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867)⟩,⟨powerIntervalFromScaled (380903313511713803/1000000000000000000:ℚ) (2451353597784,2456269417406), powerIntervalFromScaled (207629675955902251/500000000000000000:ℚ) (2779944034239,2785019561518)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20321612546998,20387518517099), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20467770879353,20534822829499)⟩,⟨powerIntervalFromScaled (266974378122195199/500000000000000000:ℚ) (4009314857104,4014539649740), powerIntervalFromScaled (22703951369235339/40000000000000000:ℚ) (4382597829970,4387752462377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16815819891711,16855774911044), powerIntervalFromScaled (65393909771/51394944000:ℚ) (16947710053117,16988584489544)⟩,⟨powerIntervalFromScaled (91684745357845199/500000000000000000:ℚ) (845175208605,848156023957), powerIntervalFromScaled (8518998009415339/40000000000000000:ℚ) (1051064146818,1054443489629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867), powerIntervalFromScaled (275736694531/205579776000:ℚ) (19021994275153,19077927251882)⟩,⟨powerIntervalFromScaled (193588078725795199/500000000000000000:ℚ) (2510377413081,2515326318866), powerIntervalFromScaled (16876369058767339/40000000000000000:ℚ) (2845025455214,2850125824072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20467770879353,20534822829499), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20614498548343,20682705773823)⟩,⟨powerIntervalFromScaled (537944853549295751/1000000000000000000:ℚ) (4053096660415,4058315702239), powerIntervalFromScaled (571936389247046993/1000000000000000000:ℚ) (4431467878099,4436609885549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65393909771/51394944000:ℚ) (16947710053117,16988584489544), powerIntervalFromScaled (32813390417/25697472000:ℚ) (17080160305369,17121962812914)⟩,⟨powerIntervalFromScaled (185938770925695751/1000000000000000000:ℚ) (862479797765,865496648351), powerIntervalFromScaled (215862093156146993/1000000000000000000:ℚ) (1071882882709,1075299108620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (19021994275153,19077927251882), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847)⟩,⟨powerIntervalFromScaled (393367193129295751/1000000000000000000:ℚ) (2569061229400,2574041069043), powerIntervalFromScaled (428477798449446993/1000000000000000000:ℚ) (2909772703172,2914895679972)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20614498548343,20682705773823), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20761795906909,20831167727661)⟩,⟨powerIntervalFromScaled (108366924284119779/200000000000000000:ℚ) (4095856384398,4101069159212), powerIntervalFromScaled (576167749748686741/1000000000000000000:ℚ) (4479304273449,4484433179355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (17080160305369,17121962812914), powerIntervalFromScaled (21953217299/17131648000:ℚ) (17213171026879,17255910285643)⟩,⟨powerIntervalFromScaled (37680159424639779/200000000000000000:ℚ) (879164790169,882215916157), powerIntervalFromScaled (218642005546886741/1000000000000000000:ℚ) (1092048927341,1095500329559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19360643854757,19419137288441)⟩,⟨powerIntervalFromScaled (79895216642019779/200000000000000000:ℚ) (2627381297057,2632389985250), powerIntervalFromScaled (434964705826686741/1000000000000000000:ℚ) (2974161376109,2979304798827)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20761795906909,20831167727661), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20909663307063,20980209067621)⟩,⟨powerIntervalFromScaled (272808849750279513/500000000000000000:ℚ) (4137577960862,4142784007750), powerIntervalFromScaled (2901462396164059/5000000000000000:ℚ) (4526089851135,4531205239303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21953217299/17131648000:ℚ) (17213171026879,17255910285643), powerIntervalFromScaled (826156537/642436800:ℚ) (17346742594974,17390427311076)⟩,⟨powerIntervalFromScaled (95377605748779513/500000000000000000:ℚ) (895213923433,898297591867), powerIntervalFromScaled (1106571517891559/5000000000000000:ℚ) (1111545015897,1115029920317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19360643854757,19419137288441), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203)⟩,⟨powerIntervalFromScaled (202751247142679513/500000000000000000:ℚ) (2685314406371,2690349924318), powerIntervalFromScaled (2206847953955059/5000000000000000:ℚ) (3038167592329,3043329370068)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20909663307063,20980209067621), powerIntervalFromScaled (962806773/685265920:ℚ) (21058101099892,21129830169332)⟩,⟨powerIntervalFromScaled (274646865687494463/500000000000000000:ℚ) (4178245724344,4183444636338), powerIntervalFromScaled (292155097713697427/500000000000000000:ℚ) (4571807844143,4576909357461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17346742594974,17390427311076), powerIntervalFromScaled (66325394023/51394944000:ℚ) (17480875385902,17525514291418)⟩,⟨powerIntervalFromScaled (96500830083044463/500000000000000000:ℚ) (910611669085,913726172915), powerIntervalFromScaled (111939303817997427/500000000000000000:ℚ) (1130354575071,1133871339232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19702543103708,19763649211544)⟩,⟨powerIntervalFromScaled (205723048390194463/500000000000000000:ℚ) (2742837869385,2747898264279), powerIntervalFromScaled (223846049824297427/500000000000000000:ℚ) (3101767973556,3106946086021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (21058101099892,21129830169332), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21207109635567,21280031407455)⟩,⟨powerIntervalFromScaled (552862364482537611/1000000000000000000:ℚ) (4217844408169,4223035830904), powerIntervalFromScaled (588220520194024853/1000000000000000000:ℚ) (4616441879451,4621529218570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66325394023/51394944000:ℚ) (17480875385902,17525514291418), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17615569774838,17661171627742)⟩,⟨powerIntervalFromScaled (195139793083537611/1000000000000000000:ℚ) (925343214787,928486871829), powerIntervalFromScaled (226334542222724853/1000000000000000000:ℚ) (1148461707142,1152008719132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19702543103708,19763649211544), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763)⟩,⟨powerIntervalFromScaled (417306564864137611/1000000000000000000:ℚ) (2799929502816,2805012887289), powerIntervalFromScaled (453931882724824853/1000000000000000000:ℚ) (3164939629150,3170132126100)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21207109635567,21280031407455), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21506840331565,21582175786751)⟩,⟨powerIntervalFromScaled (272359040060161281/500000000000000000:ℚ) (4127644523786,4132852227108), powerIntervalFromScaled (303579671269821373/500000000000000000:ℚ) (4834528613731,4839537964773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17615569774838,17661171627742), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17886644842111,17934198967008)⟩,⟨powerIntervalFromScaled (92782047023711281/500000000000000000:ℚ) (859949436581,862961049105), powerIntervalFromScaled (121180830282671373/500000000000000000:ℚ) (1268811820596,1272549814327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574)⟩,⟨powerIntervalFromScaled (205739203228061281/500000000000000000:ℚ) (2743151612456,2748212138285), powerIntervalFromScaled (238801865960971373/500000000000000000:ℚ) (3408185996848,3413417406049)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21506840331565,21582175786751), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21808858178235,21886645183579)⟩,⟨powerIntervalFromScaled (550983702465208739/1000000000000000000:ℚ) (4196983583106,4202179017559), powerIntervalFromScaled (61455597569668327/100000000000000000:ℚ) (4920555798014,4925530495527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17886644842111,17934198967008), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18159970777007,18209512515084)⟩,⟨powerIntervalFromScaled (188964153519808739/1000000000000000000:ℚ) (882996684971,886055618532), powerIntervalFromScaled (24684270884718327/100000000000000000:ℚ) (1303126727657,1306916119203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378)⟩,⟨powerIntervalFromScaled (422449259598308739/1000000000000000000:ℚ) (2850331378561,2855433678469), powerIntervalFromScaled (48983239327658327/100000000000000000:ℚ) (3536036028042,3541277851811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21808858178235,21886645183579), powerIntervalFromScaled (9230075677/6424368000:ℚ) (22113165944389,22193442560827)⟩,⟨powerIntervalFromScaled (556812762651882697/1000000000000000000:ℚ) (4261815572748,4266998058884), powerIntervalFromScaled (621517302562532937/1000000000000000000:ℚ) (5001953234798,5006893170638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18159970777007,18209512515084), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18435550543009,18487115440516)⟩,⟨powerIntervalFromScaled (191924022529082697/1000000000000000000:ℚ) (903214987256,906314725340), powerIntervalFromScaled (250884590531432937/1000000000000000000:ℚ) (1334323689242,1338158688408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087)⟩,⟨powerIntervalFromScaled (433081031302882697/1000000000000000000:ℚ) (2955418639895,2960556318000), powerIntervalFromScaled (501724973388532937/1000000000000000000:ℚ) (3661778531352,3667024170210)⟩⟩])

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (22113165944389,22193442560827), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22419766384643,22502570866377)⟩,⟨powerIntervalFromScaled (112440525012181309/200000000000000000:ℚ) (4322039182257,4327208381215), powerIntervalFromScaled (628040466116869573/1000000000000000000:ℚ) (5078606154915,5083511629816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18435550543009,18487115440516), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18713387087084,18767010894405)⟩,⟨powerIntervalFromScaled (38888216984581309/200000000000000000:ℚ) (920521028468,923655179699), powerIntervalFromScaled (254484468919669573/1000000000000000000:ℚ) (1362303086285,1366178103109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237)⟩,⟨powerIntervalFromScaled (88674259026561309/200000000000000000:ℚ) (3058258747203,3063425888209), powerIntervalFromScaled (513278837202869573/1000000000000000000:ℚ) (3785250434276,3790493829947)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22419766384643,22502570866377), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22728662239572,22814033033273)⟩,⟨powerIntervalFromScaled (2835753528968019/5000000000000000:ℚ) (4377559199800,4382715089873), powerIntervalFromScaled (634122665967804853/1000000000000000000:ℚ) (5150405697108,5155277397890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18713387087084,18767010894405), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18993483339880,19049202010621)⟩,⟨powerIntervalFromScaled (982563880188519/5000000000000000:ℚ) (934841930947,938004207721), powerIntervalFromScaled (257639563702604853/1000000000000000000:ℚ) (1386974626914,1390884249426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445)⟩,⟨powerIntervalFromScaled (2266588373639519/5000000000000000:ℚ) (3158703680066,3163894837593), powerIntervalFromScaled (524491404585004853/1000000000000000000:ℚ) (3906294937019,3911530560904)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22728662239572,22814033033273), powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085)⟩,⟨powerIntervalFromScaled (136148008279590771/250000000000000000:ℚ) (4126253333165,4131461265756), powerIntervalFromScaled (671375019032765429/1000000000000000000:ℚ) (5596981137822,5601611509271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18993483339880,19049202010621), powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624)⟩,⟨powerIntervalFromScaled (42768535787290771/250000000000000000:ℚ) (763906581472,766711215022), powerIntervalFromScaled (289026326086665429/1000000000000000000:ℚ) (1639797038154,1644027012529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511)⟩,⟨powerIntervalFromScaled (108963851069540771/250000000000000000:ℚ) (2983036832533,2988182916760), powerIntervalFromScaled (572304367175365429/1000000000000000000:ℚ) (4435621548169,4440762447052)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23987254135069,24083278465135)⟩,⟨powerIntervalFromScaled (68861923688374653/125000000000000000:ℚ) (4196003746581,4201199365838), powerIntervalFromScaled (85222368232109049/125000000000000000:ℚ) (5723764444167,5728316869685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624), powerIntervalFromScaled (1179165737/856582400:ℚ) (20136523491383,20200985184786)⟩,⟨powerIntervalFromScaled (21450867780112153/125000000000000000:ℚ) (767374544408,770186939466), powerIntervalFromScaled (36693702227746549/125000000000000000:ℚ) (1677311481797,1681584027344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254)⟩,⟨powerIntervalFromScaled (56580836370287153/125000000000000000:ℚ) (3151895704529,3157085379732), powerIntervalFromScaled (74208771771096549/125000000000000000:ℚ) (4678872668038,4683939151411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23987254135069,24083278465135), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24630392820312,24731979545280)⟩,⟨powerIntervalFromScaled (555381733555041411/1000000000000000000:ℚ) (4245870537620,4251056339430), powerIntervalFromScaled (690377488784004101/1000000000000000000:ℚ) (5829216606543,5833701150050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20136523491383,20200985184786), powerIntervalFromScaled (527069327/377904000:ℚ) (20721676850268,20790730994751)⟩,⟨powerIntervalFromScaled (170308669186441411/1000000000000000000:ℚ) (758932778059,761726240667), powerIntervalFromScaled (296252633731104101/1000000000000000000:ℚ) (1699855841845,1704153393086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107)⟩,⟨powerIntervalFromScaled (468015810515041411/1000000000000000000:ℚ) (3308983138855,3314201770343), powerIntervalFromScaled (613633571166704101/1000000000000000000:ℚ) (4909801753709,4914780901108)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24630392820312,24731979545280), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25944461795768,26057652062733)⟩,⟨powerIntervalFromScaled (493591063393590937/1000000000000000000:ℚ) (3575628178073,3580871879836), powerIntervalFromScaled (381952981702820529/500000000000000000:ℚ) (6755126124983,6758903077014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20721676850268,20790730994751), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21919363315605,21998052142518)⟩,⟨powerIntervalFromScaled (102719466389190937/1000000000000000000:ℚ) (363372990102,365093420781), powerIntervalFromScaled (178972985692070529/500000000000000000:ℚ) (2239139585491,2243919341564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542)⟩,⟨powerIntervalFromScaled (417504352796590937/1000000000000000000:ℚ) (2801862740390,2806946874097), powerIntervalFromScaled (355553682543270529/500000000000000000:ℚ) (6085912001006,6090220044917)⟩⟩])

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25944461795768,26057652062733), powerIntervalFromScaled (3387186643/2141456000:ℚ) (27295725374101,27421167380861)⟩,⟨powerIntervalFromScaled (487701777217858111/1000000000000000000:ℚ) (3513654532659,3518895015759), powerIntervalFromScaled (773791780800561673/1000000000000000000:ℚ) (6882837918640,6886502490164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21919363315605,21998052142518), powerIntervalFromScaled (1885184137/1284873600:ℚ) (23153704279245,23242637874553)⟩,⟨powerIntervalFromScaled (85191929201558111/1000000000000000000:ℚ) (276691565315,278109568855), powerIntervalFromScaled (355938830169761673/1000000000000000000:ℚ) (2220874097968,2225640839473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542), powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606)⟩,⟨powerIntervalFromScaled (435369052332958111/1000000000000000000:ℚ) (2978189500960,2983334136276), powerIntervalFromScaled (746570228875061673/1000000000000000000:ℚ) (6532991124484,6536955316555)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (27295725374101,27421167380861), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (237096268704937231/500000000000000000:ℚ) (3372786349000,3378013677110), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (23153704279245,23242637874553), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (29995213962137231/500000000000000000:ℚ) (166007808678,166980081579), powerIntervalFromScaled (86588693093044103/250000000000000000:ℚ) (2134306922257,2139009038815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (223609035998087231/500000000000000000:ℚ) (3096985251945,3102162201155), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T31Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T31Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T31Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T31Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T31Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T31Pack4Fast.wy smallRowParametersB9T31Pack4Fast.wz smallRowParametersB9T31Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T32Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8530536273129/8000000000000:ℚ),(3206536273129/8000000000000:ℚ),(-679/12500:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1063129023650696209/1000000000000000000:ℚ) (10931267159789,10932656151261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (379754819/3212184000:ℚ) (91189814884,93157817494)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (978588104797096209/1000000000000000000:ℚ) (9689640493492,9690075802137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (12240313/200761500:ℚ) (21244504262,21847184709)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1063129023650696209/1000000000000000000:ℚ) (10931267159789,10932656151261)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037), powerIntervalFromScaled (1530954473/12848736000:ℚ) (92773536967,94768301196)⟩,⟨powerIntervalFromScaled (217769573353116113/250000000000000000:ℚ) (8178733293917,8181076628138), powerIntervalFromScaled (124668906605177571/125000000000000000:ℚ) (9961441135814,9961495972716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (91189814884,93157817494), powerIntervalFromScaled (3002232961/12848736000:ℚ) (408211055288,414189344908)⟩,⟨powerIntervalFromScaled (209784047260316113/250000000000000000:ℚ) (7745558678944,7748378689079), powerIntervalFromScaled (123529597523290071/125000000000000000:ℚ) (9829115631295,9829357036239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (21244504262,21847184709), powerIntervalFromScaled (306312941/1606092000:ℚ) (261137256873,265500221953)⟩,⟨powerIntervalFromScaled (213501275334191113/250000000000000000:ℚ) (7946280173960,7948883478956), powerIntervalFromScaled (124403913906065071/125000000000000000:ℚ) (9930613969318,9930712494676)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (92773536967,94768301196), powerIntervalFromScaled (1515040877/8565824000:ℚ) (221228690345,225094506648)⟩,⟨powerIntervalFromScaled (973561664879778621/1000000000000000000:ℚ) (9617229463538,9617764316791), powerIntervalFromScaled (103114369101993903/100000000000000000:ℚ) (10456187579570,10456853180412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (408211055288,414189344908), powerIntervalFromScaled (7487679607/25697472000:ℚ) (663445225655,671677042462)⟩,⟨powerIntervalFromScaled (928903411298378621/1000000000000000000:ℚ) (8981424877151,8982799795003), powerIntervalFromScaled (99959993918783903/100000000000000000:ℚ) (9994173162477,9994181462768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (261137256873,265500221953), powerIntervalFromScaled (821016319/3212184000:ℚ) (497293777341,504124159771)⟩,⟨powerIntervalFromScaled (945658699567478621/1000000000000000000:ℚ) (9218372423127,9219441524688), powerIntervalFromScaled (101430731902933903/100000000000000000:ℚ) (10208781400125,10209082411804)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (221228690345,225094506648), powerIntervalFromScaled (10573458947/51394944000:ℚ) (308498253494,313414974694)⟩,⟨powerIntervalFromScaled (252014637834194511/250000000000000000:ℚ) (10117429657111,10117598203695), powerIntervalFromScaled (259088308674615939/250000000000000000:ℚ) (10533114630545,10533895309000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (663445225655,671677042462), powerIntervalFromScaled (968151347/3023232000:ℚ) (816653658692,826005985391)⟩,⟨powerIntervalFromScaled (239199862566769511/250000000000000000:ℚ) (9376987671759,9377847199661), powerIntervalFromScaled (248032895291865939/250000000000000000:ℚ) (9885593148646,9885755233042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (497293777341,504124159771), powerIntervalFromScaled (74016923/256974720:ℚ) (646799053448,654899968319)⟩,⟨powerIntervalFromScaled (243477512993569511/250000000000000000:ℚ) (9622242843478,9622770829686), powerIntervalFromScaled (252186681499715939/250000000000000000:ℚ) (10127477614388,10127660673566)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (10573458947/51394944000:ℚ) (308498253494,313414974694), powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595)⟩,⟨powerIntervalFromScaled (63488258472643051/62500000000000000:ℚ) (10230818861685,10231152004193), powerIntervalFromScaled (1043425849185515623/1000000000000000000:ℚ) (10637834365799,10638772987117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (816653658692,826005985391), powerIntervalFromScaled (747574441/2141456000:ℚ) (987369338049,997815356592)⟩,⟨powerIntervalFromScaled (59863186853911801/62500000000000000:ℚ) (9391431309642,9392271562944), powerIntervalFromScaled (992610308665715623/1000000000000000000:ℚ) (9892542051469,9892694344620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (646799053448,654899968319), powerIntervalFromScaled (257351689/803046000:ℚ) (817957086370,827318342658)⟩,⟨powerIntervalFromScaled (60928793190999301/62500000000000000:ℚ) (9635926950266,9636436173847), powerIntervalFromScaled (1009595769190115623/1000000000000000000:ℚ) (10139878688154,10140079678249)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595), powerIntervalFromScaled (25596558949/102789888000:ℚ) (469578953093,476152765791)⟩,⟨powerIntervalFromScaled (512957380879323787/500000000000000000:ℚ) (10379151714301,10379702885269), powerIntervalFromScaled (1040166911497237787/1000000000000000000:ℚ) (10589541117119,10590406716535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (987369338049,997815356592), powerIntervalFromScaled (37366786853/102789888000:ℚ) (1079388523490,1090366355889)⟩,⟨powerIntervalFromScaled (482246701374423787/500000000000000000:ℚ) (9487023455346,9487735349206), powerIntervalFromScaled (982608955116337787/1000000000000000000:ℚ) (9747687405299,9748042359611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (817957086370,827318342658), powerIntervalFromScaled (4326017461/12848736000:ℚ) (911803587895,921783687249)⟩,⟨powerIntervalFromScaled (490675834806423787/500000000000000000:ℚ) (9729524955253,9729905104853), powerIntervalFromScaled (999550180284237787/1000000000000000000:ℚ) (9993448504489,9993457836712)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (410964991077,416970868579), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (25596558949/102789888000:ℚ) (469578953093,476152765791), powerIntervalFromScaled (265487967/1007744000:ℚ) (531530470221,538668053072)⟩,⟨powerIntervalFromScaled (1026801806814014749/1000000000000000000:ℚ) (10392207676350,10392778183440), powerIntervalFromScaled (260228617335635907/250000000000000000:ℚ) (10600612889014,10601495201768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37366786853/102789888000:ℚ) (1079388523490,1090366355889), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1175897318091,1187394392139)⟩,⟨powerIntervalFromScaled (961929172907314749/1000000000000000000:ℚ) (9450306183041,9451067543085), powerIntervalFromScaled (244983378075710907/250000000000000000:ℚ) (9709051337175,9709459830312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4326017461/12848736000:ℚ) (911803587895,921783687249), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1011235702082,1021823278716)⟩,⟨powerIntervalFromScaled (978486284249614749/1000000000000000000:ℚ) (9688171975030,9688609310140), powerIntervalFromScaled (249173001465585907/250000000000000000:ℚ) (9951851476057,9951919918050)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (13/64:ℚ) (299971111493,304790761180)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (531530470221,538668053072), powerIntervalFromScaled (28562986319/102789888000:ℚ) (597691503038,605394609495)⟩,⟨powerIntervalFromScaled (128340390370079791/125000000000000000:ℚ) (10391049361706,10391618152362), powerIntervalFromScaled (1040709510705945883/1000000000000000000:ℚ) (10597576971171,10598454699425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1175897318091,1187394392139), powerIntervalFromScaled (13444404741/34263296000:ℚ) (1276930817737,1288932706673)⟩,⟨powerIntervalFromScaled (119796164155354791/125000000000000000:ℚ) (9399406522765,9400236119838), powerIntervalFromScaled (976272825918945883/1000000000000000000:ℚ) (9656265372142,9656746658114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1011235702082,1021823278716), powerIntervalFromScaled (948559667/2569747200:ℚ) (1116306250083,1127487183431)⟩,⟨powerIntervalFromScaled (121814233195879791/125000000000000000:ℚ) (9630933816099,9631449889099), powerIntervalFromScaled (992738987519845883/1000000000000000000:ℚ) (9894410132585,9894559792361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (299971111493,304790761180), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (28562986319/102789888000:ℚ) (597691503038,605394609495), powerIntervalFromScaled (7511550001/25697472000:ℚ) (668107203209,676375335752)⟩,⟨powerIntervalFromScaled (51284075853864629/50000000000000000:ℚ) (10375719556983,10376265648757), powerIntervalFromScaled (1039555213548573797/1000000000000000000:ℚ) (10580484200429,10581336140321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13444404741/34263296000:ℚ) (1276930817737,1288932706673), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1382523061799,1395013527817)⟩,⟨powerIntervalFromScaled (47690884893539629/50000000000000000:ℚ) (9334452196794,9335368302920), powerIntervalFromScaled (971631282078673797/1000000000000000000:ℚ) (9589465606268,9590038421504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (948559667/2569747200:ℚ) (1116306250083,1127487183431), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1227066144178,1238823636242)⟩,⟨powerIntervalFromScaled (48471834351414629/50000000000000000:ℚ) (9557932280676,9558548073203), powerIntervalFromScaled (987693738844073797/1000000000000000000:ℚ) (9821249188323,9821501604812)⟩⟩]))

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (668107203209,676375335752), powerIntervalFromScaled (16506313687/51394944000:ℚ) (821874173535,831262208059)⟩,⟨powerIntervalFromScaled (126964914050911419/125000000000000000:ℚ) (10229459072439,10229790230396), powerIntervalFromScaled (1041886270134139909/1000000000000000000:ℚ) (10615011234827,10615915307251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1382523061799,1395013527817), powerIntervalFromScaled (7463809213/17131648000:ℚ) (1607515065243,1620926930678)⟩,⟨powerIntervalFromScaled (117094105018173919/125000000000000000:ℚ) (9092187976158,9093421030833), powerIntervalFromScaled (970444684275139909/1000000000000000000:ℚ) (9572411777789,9573007854321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1227066144178,1238823636242), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1465848949625,1478698811112)⟩,⟨powerIntervalFromScaled (118871956512748919/125000000000000000:ℚ) (9293966148335,9294935850470), powerIntervalFromScaled (985990376037239909/1000000000000000000:ℚ) (9796587257730,9796874138156)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (821874173535,831262208059), powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813)⟩,⟨powerIntervalFromScaled (503988608365368773/500000000000000000:ℚ) (10116242306073,10116409138669), powerIntervalFromScaled (129234701858270371/125000000000000000:ℚ) (10496536264052,10497262123288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/17131648000:ℚ) (1607515065243,1620926930678), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1851126972379,1865374537382)⟩,⟨powerIntervalFromScaled (460901838586918773/500000000000000000:ℚ) (8881608047002,8883109143658), powerIntervalFromScaled (119414190711920371/125000000000000000:ℚ) (9355782992772,9356670760308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1465848949625,1478698811112), powerIntervalFromScaled (144618763/321218400:ℚ) (1727958474301,1741803100069)⟩,⟨powerIntervalFromScaled (467080410452568773/500000000000000000:ℚ) (9055565003689,9056845177985), powerIntervalFromScaled (121185017157145371/125000000000000000:ℚ) (9558556284971,9559171228466)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813), powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820)⟩,⟨powerIntervalFromScaled (464232726226517907/500000000000000000:ℚ) (8975257396457,8976640156583), powerIntervalFromScaled (514187072703512769/500000000000000000:ℚ) (10415362721936,10415967579708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1851126972379,1865374537382), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (471288651381162769/500000000000000000:ℚ) (9174651369196,9175777558105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1727958474301,1741803100069), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (477447076285062769/500000000000000000:ℚ) (9349801110740,9350696832372)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919)⟩,⟨powerIntervalFromScaled (6750304023081/10000000000000:ℚ) (5641424524373,5646028033031), powerIntervalFromScaled (497960968139326213/500000000000000000:ℚ) (9940653415218,9940737727540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (306420629/377904000:ℚ) (6304640449383,6317873979072)⟩,⟨powerIntervalFromScaled (77484781577/156250000000:ℚ) (3600045414459,3605289962540), powerIntervalFromScaled (440104187760476213/500000000000000000:ℚ) (8303899236004,8306098674985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (674132563/803046000:ℚ) (6804727547547,6816645239412)⟩,⟨powerIntervalFromScaled (1115063690147/2500000000000:ℚ) (3084962744249,3090136722819), powerIntervalFromScaled (440104187760476213/500000000000000000:ℚ) (8303899236004,8306098674985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449)⟩,⟨powerIntervalFromScaled (333646763520184377/1000000000000000000:ℚ) (2021201953411,2025812054928), powerIntervalFromScaled (230950151027808887/250000000000000000:ℚ) (8909647954296,8911113766079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6304640449383,6317873979072), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (87026612879184377/1000000000000000000:ℚ) (285413787561,286863804577), powerIntervalFromScaled (186090207882408887/250000000000000000:ℚ) (6504848272662,6508835426630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6804727547547,6816645239412), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (173588030428308887/250000000000000000:ℚ) (5878164842654,5882616950922)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (220364218337859229/250000000000000000:ℚ) (8321061379006,8323240877528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (158660881300284229/250000000000000000:ℚ) (5156569042731,5161437777587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (588930576881696209/1000000000000000000:ℚ) (4624561326250,4629646020660)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578)⟩,⟨powerIntervalFromScaled (3043465512353451/125000000000000000:ℚ) (44635599549,44981129750), powerIntervalFromScaled (590371873211309063/1000000000000000000:ℚ) (4641056191581,4646135450707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20504549067520,20571890141237)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (41330014183384049/125000000000000000:ℚ) (1994725711940,1999312988407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23885847826114,23981002304976)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (83943916230121549/125000000000000000:ℚ) (5599122253872,5603751342663)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (278644741081212769/500000000000000000:ℚ) (4267131509872,4272312871685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20504549067520,20571890141237), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (484142554067861673/1000000000000000000:ℚ) (3476365482487,3481603280101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23885847826114,23981002304976), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (66602391305587231/500000000000000000:ℚ) (530587699951,532812347724), powerIntervalFromScaled (913945181284661673/1000000000000000000:ℚ) (8771532277712,8773170669767)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T32Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T32Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2953011445098,2969429480909)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (49037531/100380750:ℚ) (2067911511600,2082778899645)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54191120964221549/125000000000000000:ℚ) (2959872281893,2965011340337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (322836769/535364000:ℚ) (3286505940733,3303171200443)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2953011445098,2969429480909), powerIntervalFromScaled (19124323/30232320:ℚ) (3651338592721,3668098264854)⟩,⟨powerIntervalFromScaled (40073995668940771/250000000000000000:ℚ) (694822085814,697467278229), powerIntervalFromScaled (215703016992197427/500000000000000000:ℚ) (2938783494524,2943915932105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2067911511600,2082778899645), powerIntervalFromScaled (120138137/214145600:ℚ) (2803740548285,2819993486234)⟩,⟨powerIntervalFromScaled (61276615134440771/250000000000000000:ℚ) (1289796859066,1293566439825), powerIntervalFromScaled (259958013667097427/500000000000000000:ℚ) (3856757568783,3861997028854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3286505940733,3303171200443), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4218934732571,4235517012216)⟩,⟨powerIntervalFromScaled (25888526984890771/250000000000000000:ℚ) (367681729239,369416355134), powerIntervalFromScaled (199028292210447427/500000000000000000:ℚ) (2613793119552,2618795252655)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3651338592721,3668098264854), powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716)⟩,⟨powerIntervalFromScaled (140027608869029513/500000000000000000:ℚ) (1566186647514,1570329504098), powerIntervalFromScaled (517128349547196209/1000000000000000000:ℚ) (3826672861405,3831914209509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2803740548285,2819993486234), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (178413819129079513/500000000000000000:ℚ) (2228956687979,2233729214827), powerIntervalFromScaled (601888153990796209/1000000000000000000:ℚ) (4773512642342,4778545252441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4218934732571,4235517012216), powerIntervalFromScaled (120138137/160609200:ℚ) (5279624591751,5294975297384)⟩,⟨powerIntervalFromScaled (97660289535629513/500000000000000000:ℚ) (926592208276,929738321560), powerIntervalFromScaled (460368735562196209/1000000000000000000:ℚ) (3230523200952,3235728730673)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4852171832581,4868147575990)⟩,⟨powerIntervalFromScaled (98435091483266113/250000000000000000:ℚ) (2572612035108,2577593684720), powerIntervalFromScaled (125403927000362687/250000000000000000:ℚ) (3660616991975,3665862624078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4140150871398,4156779648993)⟩,⟨powerIntervalFromScaled (116219289658191113/250000000000000000:ℚ) (3276708791364,3281922358089), powerIntervalFromScaled (144605426766387687/250000000000000000:ℚ) (4504851356273,4509972966684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5279624591751,5294975297384), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5858902316872,5873157370979)⟩,⟨powerIntervalFromScaled (73309846608541113/250000000000000000:ℚ) (1674730055779,1678999710594), powerIntervalFromScaled (104193432981787687/250000000000000000:ℚ) (2794723518450,2799804875859)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4852171832581,4868147575990), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5070489979800,5086166943604)⟩,⟨powerIntervalFromScaled (86920157606758619/200000000000000000:ℚ) (2970537466220,2975679791378), powerIntervalFromScaled (487042707575196449/1000000000000000000:ℚ) (3506740227406,3511980255319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4140150871398,4156779648993), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4390637604396,4407095557339)⟩,⟨powerIntervalFromScaled (100501585332058619/200000000000000000:ℚ) (3670105049401,3675350721325), powerIntervalFromScaled (558244803693496449/1000000000000000000:ℚ) (4277790626202,4282969705194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5858902316872,5873157370979), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6160912577468,6174491614268)⟩,⟨powerIntervalFromScaled (65153664193478619/200000000000000000:ℚ) (1952058366852,1956607802443), powerIntervalFromScaled (386369659146096449/1000000000000000000:ℚ) (2502764098532,2507708848766)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5070489979800,5086166943604), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918)⟩,⟨powerIntervalFromScaled (439914864426440109/1000000000000000000:ℚ) (3023592541669,3028750310200), powerIntervalFromScaled (61288345461840071/125000000000000000:ℚ) (3541025209992,3546267305056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4390637604396,4407095557339), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4649170941872,4665384522001)⟩,⟨powerIntervalFromScaled (504315020218140109/1000000000000000000:ℚ) (3689345665699,3694591311166), powerIntervalFromScaled (69786500154390071/125000000000000000:ℚ) (4278317454584,4283496419766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6160912577468,6174491614268), powerIntervalFromScaled (878544601/1070728000:ℚ) (6471221117100,6484035636341)⟩,⟨powerIntervalFromScaled (322449908784140109/1000000000000000000:ℚ) (1923161698644,1927684752611), powerIntervalFromScaled (47658062990990071/125000000000000000:ℚ) (2454740229669,2459658002023)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918), powerIntervalFromScaled (1524146347/2015488000:ℚ) (5407819607412,5422951640053)⟩,⟨powerIntervalFromScaled (453775951539278621/1000000000000000000:ℚ) (3163356121274,3168548279761), powerIntervalFromScaled (14987477849427339/31250000000000000:ℚ) (3428948540363,3434182099062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4649170941872,4665384522001), powerIntervalFromScaled (18375384511/25697472000:ℚ) (4781468235378,4797531275767)⟩,⟨powerIntervalFromScaled (516317987967878621/1000000000000000000:ℚ) (3817941279152,3823183112245), powerIntervalFromScaled (8501376980180857/15625000000000000:ℚ) (4120693147879,4125901990116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6471221117100,6484035636341), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6629498878538,6641897250744)⟩,⟨powerIntervalFromScaled (331881390470178621/1000000000000000000:ℚ) (2005642999515,2010239748073), powerIntervalFromScaled (5654423581387107/15625000000000000:ℚ) (2275104412003,2279909174421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524146347/2015488000:ℚ) (5407819607412,5422951640053), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5522900424689,5537824398536)⟩,⟨powerIntervalFromScaled (454001937917084417/1000000000000000000:ℚ) (3165651132489,3170843781149), powerIntervalFromScaled (479280432244062577/1000000000000000000:ℚ) (3425628360104,3430861587135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18375384511/25697472000:ℚ) (4781468235378,4797531275767), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4915792849570,4931686040944)⟩,⟨powerIntervalFromScaled (514615773676284417/1000000000000000000:ℚ) (3799620430934,3804863189086), powerIntervalFromScaled (541915569447462577/1000000000000000000:ℚ) (4096747728954,4101960366340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6629498878538,6641897250744), powerIntervalFromScaled (431016251/513949440:ℚ) (6789865091779,6801824355086)⟩,⟨powerIntervalFromScaled (327601942262084417/1000000000000000000:ℚ) (1968083340909,1972647143169), powerIntervalFromScaled (357112505131462577/1000000000000000000:ℚ) (2231549140433,2236323514044)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5522900424689,5537824398536), powerIntervalFromScaled (79226612579/102789888000:ℚ) (5639304279489,5654006734800)⟩,⟨powerIntervalFromScaled (45350626998791873/100000000000000000:ℚ) (3160618045403,3165809615982), powerIntervalFromScaled (119560619771577863/250000000000000000:ℚ) (3414827458749,3420059575080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4915792849570,4931686040944), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5052149897149,5067853628034)⟩,⟨powerIntervalFromScaled (51212158066451873/100000000000000000:ℚ) (3772825509562,3778069393813), powerIntervalFromScaled (134738309149552863/250000000000000000:ℚ) (4064168175884,4069385656419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6789865091779,6801824355086), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6952324299816,6963821217531)⟩,⟨powerIntervalFromScaled (32252482171481873/100000000000000000:ℚ) (1923812547181,1928336202131), powerIntervalFromScaled (87886503094327863/250000000000000000:ℚ) (2181062451764,2185800081881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (79226612579/102789888000:ℚ) (5639304279489,5654006734800), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984)⟩,⟨powerIntervalFromScaled (226146840437906591/500000000000000000:ℚ) (3148315821592,3153504708930), powerIntervalFromScaled (47649061676773903/100000000000000000:ℚ) (3396621919450,3401852053365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5052149897149,5067853628034), powerIntervalFromScaled (190739977/256974720:ℚ) (5190544439879,5206038799017)⟩,⟨powerIntervalFromScaled (254419950986256591/500000000000000000:ℚ) (3737661395274,3742906345631), powerIntervalFromScaled (53520605500173903/100000000000000000:ℚ) (4023073923176,4028296981582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6952324299816,6963821217531), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7116881006538,7127892069041)⟩,⟨powerIntervalFromScaled (158327287485056591/500000000000000000:ℚ) (1873021395143,1877497197798), powerIntervalFromScaled (34518861473503903/100000000000000000:ℚ) (2123847556569,2128541529831)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5876091127064,5890309567250)⟩,⟨powerIntervalFromScaled (112592273020294511/250000000000000000:ℚ) (3128820974005,3134005468902), powerIntervalFromScaled (474030243691979907/1000000000000000000:ℚ) (3371105036449,3376332157600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5190544439879,5206038799017), powerIntervalFromScaled (6435622921/8565824000:ℚ) (5330981489718,5346246268435)⟩,⟨powerIntervalFromScaled (126193855490669511/250000000000000000:ℚ) (3694252726837,3699498342644), powerIntervalFromScaled (530679167992479907/1000000000000000000:ℚ) (3973603861764,3978832841043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7116881006538,7127892069041), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7283539677477,7294041104103)⟩,⟨powerIntervalFromScaled (77498984598969511/250000000000000000:ℚ) (1815927356128,1820347020111), powerIntervalFromScaled (338045511326579907/1000000000000000000:ℚ) (2060133404857,2064776172459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5876091127064,5890309567250), powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085)⟩,⟨powerIntervalFromScaled (223868814938154619/500000000000000000:ℚ) (3102227474440,3107405698111), powerIntervalFromScaled (117716747756640939/250000000000000000:ℚ) (3338387265185,3343610120355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435622921/8565824000:ℚ) (5330981489718,5346246268435), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5473466009906,5488480704433)⟩,⟨powerIntervalFromScaled (249966516320754619/500000000000000000:ℚ) (3642744005621,3647989467461), powerIntervalFromScaled (131344488690290939/250000000000000000:ℚ) (3915916465304,3921151239933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7283539677477,7294041104103), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7452304740537,7462272481416)⟩,⟨powerIntervalFromScaled (151276927471604619/500000000000000000:ℚ) (1752775499210,1757130081898), powerIntervalFromScaled (82530533996315939/250000000000000000:ℚ) (1990175520312,1994758823795)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6118200014008,6131878812596)⟩,⟨powerIntervalFromScaled (27775290253886801/62500000000000000:ℚ) (3068646728327,3073816568513), powerIntervalFromScaled (11675168626505857/25000000000000000:ℚ) (3298596237216,3303813287872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5473466009906,5488480704433), powerIntervalFromScaled (19772610889/25697472000:ℚ) (5618002916020,5632746729768)⟩,⟨powerIntervalFromScaled (30894865771561801/62500000000000000:ℚ) (3583299776896,3588543770083), powerIntervalFromScaled (12982701315870857/25000000000000000:ℚ) (3850189991047,3855429891902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7452304740537,7462272481416), powerIntervalFromScaled (267237269/302323200:ℚ) (7623180586701,7632590324571)⟩,⟨powerIntervalFromScaled (18395843304043051/62500000000000000:ℚ) (1683839632504,1688119463133), powerIntervalFromScaled (8035604489293357/25000000000000000:ℚ) (1914257043096,1918771843046)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (541242241880,548465096320), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6118200014008,6131878812596), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796)⟩,⟨powerIntervalFromScaled (344043538729289/781250000000000:ℚ) (3028207618194,3033366667020), powerIntervalFromScaled (462455673134115623/1000000000000000000:ℚ) (3251876842656,3257086204392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19772610889/25697472000:ℚ) (5618002916020,5632746729768), powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782)⟩,⟨powerIntervalFromScaled (1524797647734031/3125000000000000:ℚ) (3516104892906,3521345532664), powerIntervalFromScaled (512475382932915623/1000000000000000000:ℚ) (3776622760614,3781866501725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7623180586701,7632590324571), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7796171570710,7804998722705)⟩,⟨powerIntervalFromScaled (1783376670516187/6250000000000000:ℚ) (1609423723677,1613618334918), powerIntervalFromScaled (311957615864815623/1000000000000000000:ℚ) (1832690015667,1837126423780)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530)⟩,⟨powerIntervalFromScaled (211557650442373787/500000000000000000:ℚ) (2856879621376,2861984285057), powerIntervalFromScaled (115936682424585907/250000000000000000:ℚ) (3265109053141,3270320689094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6063976411831,6077779908767)⟩,⟨powerIntervalFromScaled (232876023730523787/500000000000000000:ℚ) (3285695187923,3290910210188), powerIntervalFromScaled (127853164238285907/250000000000000000:ℚ) (3765220453858,3770464608406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7796171570710,7804998722705), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8148516194040,8156103371987)⟩,⟨powerIntervalFromScaled (128959850569523787/500000000000000000:ℚ) (1389171886952,1393084560931), powerIntervalFromScaled (77063801895210907/250000000000000000:ℚ) (1801093196611,1805497858817)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023)⟩,⟨powerIntervalFromScaled (51420791075979791/125000000000000000:ℚ) (2742063328804,2747123400240), powerIntervalFromScaled (450185873486373797/1000000000000000000:ℚ) (3126967067152,3132151135343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6063976411831,6077779908767), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6371642069541,6384709435896)⟩,⟨powerIntervalFromScaled (56098955040067291/125000000000000000:ℚ) (3112870737119,3118051509504), powerIntervalFromScaled (492926722669273797/1000000000000000000:ℚ) (3568620260272,3573863675324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8148516194040,8156103371987), powerIntervalFromScaled (397992053/428291200:ℚ) (8509372748582,8515618477025)⟩,⟨powerIntervalFromScaled (29462592025954791/125000000000000000:ℚ) (1218337917068,1221997892151), powerIntervalFromScaled (284472744448373797/1000000000000000000:ℚ) (1602301213341,1606487414167)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957)⟩,⟨powerIntervalFromScaled (46298199964686419/125000000000000000:ℚ) (2353382350671,2358238754395), powerIntervalFromScaled (55172080289920371/125000000000000000:ℚ) (3038238295799,3043400092743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6371642069541,6384709435896), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7011981168430,7023303966756)⟩,⟨powerIntervalFromScaled (49564392067198919/125000000000000000:ℚ) (2599062622379,2604057535545), powerIntervalFromScaled (59862603158195371/125000000000000000:ℚ) (3421676944130,3426909770458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8509372748582,8515618477025), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9256755526973,9260005701691)⟩,⟨powerIntervalFromScaled (21605620380511419/125000000000000000:ℚ) (775451744695,778282130410), powerIntervalFromScaled (33140969670182871/125000000000000000:ℚ) (1446081372069,1450071374378)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (200141576056512769/500000000000000000:ℚ) (2635116820495,2640129195610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7011981168430,7023303966756), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (213245941578612769/500000000000000000:ℚ) (2890149141293,2895265485097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9256755526973,9260005701691), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (15154947201967907/500000000000000000:ℚ) (61410690042,61857950239), powerIntervalFromScaled (101007223651462769/500000000000000000:ℚ) (973207521791,976443616110)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265)⟩,⟨powerIntervalFromScaled (75800598147/2000000000000:ℚ) (85039561103,85619188725), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (429021187/401523000:ℚ) (11561191757257,11568852599727)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3196156732273/10000000000000:ℚ) (1898588468437,1903088601068)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11572200301940,11579918763736)⟩,⟨powerIntervalFromScaled (23112449091484377/1000000000000000000:ℚ) (41375539501,41700339351), powerIntervalFromScaled (31654025041380489/250000000000000000:ℚ) (492795266795,494913564430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11561191757257,11568852599727), powerIntervalFromScaled (473147337/428291200:ℚ) (12437508061321,12449902425833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63885917118215623/1000000000000000000:ℚ) (181939931062,182981619574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15436033061295,15466661960584)⟩,⟨powerIntervalFromScaled (57223902230444511/250000000000000000:ℚ) (1167439747874,1171018025299), powerIntervalFromScaled (365561870593315623/1000000000000000000:ℚ) (2308870920411,2313698422569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11572200301940,11579918763736), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102088854261421379/1000000000000000000:ℚ) (360128107825,361837800014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12437508061321,12449902425833), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13348720247956,13366337265974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12167477131403903/100000000000000000:ℚ) (465033125237,467070675756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15436033061295,15466661960584), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16458866559448,16496357191294)⟩,⟨powerIntervalFromScaled (284294421674078621/1000000000000000000:ℚ) (1600838380463,1605022848360), powerIntervalFromScaled (43467676384603903/100000000000000000:ℚ) (2971293922404,2976436477188)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12631959897662,12645443775875)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (57216659201359891/1000000000000000000:ℚ) (154946285887,155869088146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13348720247956,13366337265974), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13817479621488,13837895935929)⟩,⟨powerIntervalFromScaled (50345497213840109/1000000000000000000:ℚ) (128602258352,129402522061), powerIntervalFromScaled (15720669408452571/125000000000000000:ℚ) (487979605139,490084060119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16458866559448,16496357191294), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16983679033947,17024805033679)⟩,⟨powerIntervalFromScaled (361360128363040109/1000000000000000000:ℚ) (2270316766171,2275118246795), powerIntervalFromScaled (55557033130327571/125000000000000000:ℚ) (3069165949793,3074335923576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12631959897662,12645443775875), powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9793305567921381/200000000000000000:ℚ) (123503656740,124279356552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13817479621488,13837895935929), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14295043060772,14318386371162)⟩,⟨powerIntervalFromScaled (13917088908598619/200000000000000000:ℚ) (206057296656,207200313801), powerIntervalFromScaled (148718527949496449/1000000000000000000:ℚ) (622944833889,625413693935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16983679033947,17024805033679), powerIntervalFromScaled (331943657/256974720:ℚ) (17517454588645,17562354532997)⟩,⟨powerIntervalFromScaled (77241077157778619/200000000000000000:ℚ) (2501214252913,2506158153158), powerIntervalFromScaled (473115344132996449/1000000000000000000:ℚ) (3361631879361,3366857812072)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13180806322469,13197438864524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3406675529464891/125000000000000000:ℚ) (52601849295,52996644770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14295043060772,14318386371162), powerIntervalFromScaled (10161559929/8565824000:ℚ) (14537134440457,14561989689037)⟩,⟨powerIntervalFromScaled (12825763813847609/125000000000000000:ℚ) (362789032864,364507534084), powerIntervalFromScaled (36388790001487687/250000000000000000:ℚ) (603737887315,606157675415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17517454588645,17562354532997), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17787711061901,17834550464874)⟩,⟨powerIntervalFromScaled (53105907912260109/125000000000000000:ℚ) (2873929591586,2879040309685), powerIntervalFromScaled (118202809397412687/250000000000000000:ℚ) (3358484915849,3363710445349)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13180806322469,13197438864524), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24170540400081279/1000000000000000000:ℚ) (44163242705,44505791007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10161559929/8565824000:ℚ) (14537134440457,14561989689037), powerIntervalFromScaled (614351017/513949440:ℚ) (14781436558436,14807836331335)⟩,⟨powerIntervalFromScaled (111462271398718721/1000000000000000000:ℚ) (409285603155,411153699283), powerIntervalFromScaled (77728059695451351/500000000000000000:ℚ) (664475502227,667047610044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17787711061901,17834550464874), powerIntervalFromScaled (5610017971/4282912000:ℚ) (18060217319907,18109031447813)⟩,⟨powerIntervalFromScaled (436519933543118721/1000000000000000000:ℚ) (2989664000344,2994812047328), powerIntervalFromScaled (242787815519351351/500000000000000000:ℚ) (3491364454684,3496603400676)⟩⟩])

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13553760565367,13572592875190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5391943760008471/250000000000000000:ℚ) (37409841473,37708923824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14781436558436,14807836331335), powerIntervalFromScaled (30950421913/25697472000:ℚ) (15027952613523,15055929714987)⟩,⟨powerIntervalFromScaled (29979554333891529/250000000000000000:ℚ) (455286509477,457295156909), powerIntervalFromScaled (3299227097167247/20000000000000000:ℚ) (724473485520,727188258616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (18060217319907,18109031447813), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18334976332212,18385800656764)⟩,⟨powerIntervalFromScaled (111949073370666529/250000000000000000:ℚ) (3102819551672,3107997918491), powerIntervalFromScaled (9958968980721247/20000000000000000:ℚ) (3621699500725,3626944601860)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836), powerIntervalFromScaled (63/128:ℚ) (2102264107618,2117219911950)⟩ ![
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13553760565367,13572592875190), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13647883171293,13667278138524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (221414314279791/20000000000000000:ℚ) (14161369067,14294357929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (15027952613523,15055929714987), powerIntervalFromScaled (62133714889/51394944000:ℚ) (15152041861748,15180819996954)⟩,⟨powerIntervalFromScaled (2726969782032209/20000000000000000:ℚ) (548925611209,551200459128), powerIntervalFromScaled (80760830335332809/500000000000000000:ℚ) (702574382639,705237938203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18334976332212,18385800656764), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18473201544667,18525044333368)⟩,⟨powerIntervalFromScaled (9341017219410209/20000000000000000:ℚ) (3299050134083,3304267254793), powerIntervalFromScaled (247972047156032809/500000000000000000:ℚ) (3600484180615,3605728741740)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2102264107618,2117219911950), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13647883171293,13667278138524), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5736017465212879/500000000000000000:ℚ) (14915284393,15054240572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62133714889/51394944000:ℚ) (15152041861748,15180819996954), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (35094827426716113/250000000000000000:ℚ) (572721897892,575060587431), powerIntervalFromScaled (82933551237212879/500000000000000000:ℚ) (730274949357,733003131295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18473201544667,18525044333368), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (118123819499691113/250000000000000000:ℚ) (3355216273151,3360441379401), powerIntervalFromScaled (250862951881662879/500000000000000000:ℚ) (3661788422143,3667034061057)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (65/128:ℚ) (2251891446900,2267203051943)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13837190726834,13857726368434)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12654845662696209/1000000000000000000:ℚ) (17207091601,17363862237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (12519891403/10278988800:ℚ) (15401884777502,15432289854266)⟩,⟨powerIntervalFromScaled (144308357529939833/1000000000000000000:ℚ) (596219692845,598620036453), powerIntervalFromScaled (170111194245896209/1000000000000000000:ℚ) (757651303156,760441880098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18751345220081,18805251796093)⟩,⟨powerIntervalFromScaled (477838884212439833/1000000000000000000:ℚ) (3410630553857,3415862225478), powerIntervalFromScaled (507407388428596209/1000000000000000000:ℚ) (3722344006916,3727589274536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2251891446900,2267203051943), powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586)⟩ ![
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13837190726834,13857726368434), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13932376099832,13953489787130)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (137154321375339/10000000000000000:ℚ) (19347293688,19520302304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12519891403/10278988800:ℚ) (15401884777502,15432289854266), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15527639232615,15558870271055)⟩,⟨powerIntervalFromScaled (74067604056859183/500000000000000000:ℚ) (619388942725,621848782405), powerIntervalFromScaled (1742534805300339/10000000000000000:ℚ) (784673485920,787524264750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18751345220081,18805251796093), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18891264415147,18946216365097)⟩,⟨powerIntervalFromScaled (241540626185809183/500000000000000000:ℚ) (3465270666598,3470507555436), powerIntervalFromScaled (5129880899342339/10000000000000000:ℚ) (3782127611803,3787371135747)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586), powerIntervalFromScaled (67/128:ℚ) (2407147111260,2422780024950)⟩ ![
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13932376099832,13953489787130), powerIntervalFromScaled (239938839227/205579776000:ℚ) (14027916151010,14049613042122)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2930665118340161/200000000000000000:ℚ) (21304146729,21491703272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15527639232615,15558870271055), powerIntervalFromScaled (21021733047/17131648000:ℚ) (15653949542296,15686014905478)⟩,⟨powerIntervalFromScaled (3037188852558269/20000000000000000:ℚ) (642200936684,644718144937), powerIntervalFromScaled (35658702385460161/200000000000000000:ℚ) (811312743005,814221569355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18891264415147,18946216365097), powerIntervalFromScaled (68950313093/51394944000:ℚ) (19031749001513,19087755346009)⟩,⟨powerIntervalFromScaled (9764439217622269/20000000000000000:ℚ) (3519114797679,3524355626539), powerIntervalFromScaled (103693511196080161/200000000000000000:ℚ) (3841116402032,3846356885596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2407147111260,2422780024950), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (14027916151010,14049613042122), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (773403160811053/50000000000000000:ℚ) (23051243459,23251569526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21021733047/17131648000:ℚ) (15653949542296,15686014905478), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15780816097385,15813724175141)⟩,⟨powerIntervalFromScaled (77740323856447831/500000000000000000:ℚ) (664628224086,667200704590), powerIntervalFromScaled (9111542246221053/50000000000000000:ℚ) (837541456577,840506215125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (19031749001513,19087755346009), powerIntervalFromScaled (1017399767/755808000:ℚ) (19172799342721,19229869127618)⟩,⟨powerIntervalFromScaled (246630296817297831/500000000000000000:ℚ) (3572141619576,3577385181144), powerIntervalFromScaled (26192267008606053/50000000000000000:ℚ) (3899288021819,3904524242933)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (69/128:ℚ) (2568065322165,2583983137280)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14220061128786,14242939959029)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16159187993542527/1000000000000000000:ℚ) (24566668248,24777915984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15780816097385,15813724175141), powerIntervalFromScaled (63530941267/51394944000:ℚ) (15908239287553,15941998496418)⟩,⟨powerIntervalFromScaled (993740095816073/6250000000000000:ℚ) (686644541751,689270229800), powerIntervalFromScaled (186065041732442527/1000000000000000000:ℚ) (863333086124,866351700698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19172799342721,19229869127618), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19314415801323,19372558097667)⟩,⟨powerIntervalFromScaled (3113729624151073/6250000000000000:ℚ) (3624330281794,3629575437530), powerIntervalFromScaled (529121001857342527/1000000000000000000:ℚ) (3956620585553,3961851395710)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2568065322165,2583983137280), powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165)⟩ ![
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14220061128786,14242939959029), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14316666474502,14340144068564)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3345249708235023/200000000000000000:ℚ) (25832414765,26052681510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63530941267/51394944000:ℚ) (15908239287553,15941998496418), powerIntervalFromScaled (125027083/100774400:ℚ) (16036219501310,16070838284459)⟩,⟨powerIntervalFromScaled (32482468524248423/200000000000000000:ℚ) (708224749390,710901612128), powerIntervalFromScaled (37959134026135023/200000000000000000:ℚ) (888662115194,891732548726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19314415801323,19372558097667), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19456598738882,19515822642851)⟩,⟨powerIntervalFromScaled (100605998799648423/200000000000000000:ℚ) (3675660402294,3680906081304), powerIntervalFromScaled (106858821193975023/200000000000000000:ℚ) (4013092669493,4018316992653)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165), powerIntervalFromScaled (71/128:ℚ) (2734679493156,2750843923110)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14316666474502,14340144068564), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14413627336640,14437708909644)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171687989632357/10000000000000000:ℚ) (26833979404,27061319434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (16036219501310,16070838284459), powerIntervalFromScaled (63996683393/51394944000:ℚ) (16164757126018,16200243953201)⟩,⟨powerIntervalFromScaled (16572203176580841/100000000000000000:ℚ) (729344772133,732070808610), powerIntervalFromScaled (1934223033189357/10000000000000000:ℚ) (913504003624,916624257956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19456598738882,19515822642851), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19599348515980,19659663148834)⟩,⟨powerIntervalFromScaled (50775995552300841/100000000000000000:ℚ) (3726112059430,3731357257319), powerIntervalFromScaled (5393642228822357/10000000000000000:ℚ) (4068683303993,4073900135470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2734679493156,2750843923110), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14413627336640,14437708909644), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4371599676547759/250000000000000000:ℚ) (27560078931,27792513185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63996683393/51394944000:ℚ) (16164757126018,16200243953201), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16293852547890,16330215915370)⟩,⟨powerIntervalFromScaled (168927089854794803/1000000000000000000:ℚ) (749981549234,752754790295), powerIntervalFromScaled (49236129943322759/250000000000000000:ℚ) (937835144540,941003260102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19599348515980,19659663148834), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19742665492224,19804080000246)⟩,⟨powerIntervalFromScaled (512386228850994803/1000000000000000000:ℚ) (3775665784391,3780909562089), powerIntervalFromScaled (136082732065222759/250000000000000000:ℚ) (4123371966166,4128580371481)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (73/128:ℚ) (2907022271543,2923393184547)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699), powerIntervalFromScaled (14377899169/12092928000:ℚ) (14608616442664,14633921675611)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4419653105285317/250000000000000000:ℚ) (28002460903,28237985349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16293852547890,16330215915370), powerIntervalFromScaled (21487475173/17131648000:ℚ) (16423506152006,16460754582494)⟩,⟨powerIntervalFromScaled (172027128760819357/1000000000000000000:ℚ) (770112988171,772931496210), powerIntervalFromScaled (50090475777360317/250000000000000000:ℚ) (961632825625,964846881003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19742665492224,19804080000246), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19886550026252,19949073580695)⟩,⟨powerIntervalFromScaled (516908423194219357/1000000000000000000:ℚ) (3824302554093,3829544036664), powerIntervalFromScaled (137298450732385317/250000000000000000:ℚ) (4177138572992,4182337686720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2907022271543,2923393184547), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (14377899169/12092928000:ℚ) (14608616442664,14633921675611), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14706645101497,14732570043719)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17745009832267433/1000000000000000000:ℚ) (28155787582,28392380721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21487475173/17131648000:ℚ) (16423506152006,16460754582494), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16553718322315,16591860364910)⟩,⟨powerIntervalFromScaled (87510882508863413/500000000000000000:ℚ) (789717923492,792579792073), powerIntervalFromScaled (203674041951367433/1000000000000000000:ℚ) (984875194141,988133305534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19886550026252,19949073580695), powerIntervalFromScaled (35290205267/25697472000:ℚ) (20031002475738,20094644272769)⟩,⟨powerIntervalFromScaled (260663076221163413/500000000000000000:ℚ) (3872003784516,3877242159950), powerIntervalFromScaled (553952432737267433/1000000000000000000:ℚ) (4229963474847,4235152499434)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (75/128:ℚ) (3085125576842,3101661028552)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14706645101497,14732570043719), powerIntervalFromScaled (49183886951/41115955200:ℚ) (14805030106652,14831580029821)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8842582804350169/500000000000000000:ℚ) (28017582022,28253211917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16553718322315,16591860364910), powerIntervalFromScaled (12985633529/10278988800:ℚ) (16684489441646,16723533671768)⟩,⟨powerIntervalFromScaled (22238827462839939/125000000000000000:ℚ) (808776079849,811679433218), powerIntervalFromScaled (103440264901700169/500000000000000000:ℚ) (1007541225286,1010841545878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (20031002475738,20094644272769), powerIntervalFromScaled (23604427199/17131648000:ℚ) (20176023197398,20240792458047)⟩,⟨powerIntervalFromScaled (65704879380627439/125000000000000000:ℚ) (3918751324441,3923985842421), powerIntervalFromScaled (279303204215650169/500000000000000000:ℚ) (4281827449415,4287005653974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3085125576842,3101661028552), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (49183886951/41115955200:ℚ) (14805030106652,14831580029821), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8749329621352251/500000000000000000:ℚ) (27588230697,27820861902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12985633529/10278988800:ℚ) (16684489441646,16723533671768), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16815819891711,16855774911044)⟩,⟨powerIntervalFromScaled (180693318324913803/1000000000000000000:ℚ) (827268038748,830211031240), powerIntervalFromScaled (104990482464752251/500000000000000000:ℚ) (1029610693562,1032951412803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (20176023197398,20240792458047), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20321612546998,20387518517099)⟩,⟨powerIntervalFromScaled (529846693900113803/1000000000000000000:ℚ) (3964527449587,3969757420241), powerIntervalFromScaled (281577662767502251/500000000000000000:ℚ) (4332711695961,4337878415056)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176), powerIntervalFromScaled (82471527879/68526592000:ℚ) (15002869980198,15030685736509)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (687402997275339/40000000000000000:ℚ) (26871041720,27098642451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16815819891711,16855774911044), powerIntervalFromScaled (65393909771/51394944000:ℚ) (16947710053117,16988584489544)⟩,⟨powerIntervalFromScaled (91684745357845199/500000000000000000:ℚ) (845175208605,848156023957), powerIntervalFromScaled (8518998009415339/40000000000000000:ℚ) (1051064146818,1054443489629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20321612546998,20387518517099), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20467770879353,20534822829499)⟩,⟨powerIntervalFromScaled (266974378122195199/500000000000000000:ℚ) (4009314857104,4014539649740), powerIntervalFromScaled (22703951369235339/40000000000000000:ℚ) (4382597829970,4387752462377)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (82471527879/68526592000:ℚ) (15002869980198,15030685736509), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15102325259455,15130781896013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16744001466046993/1000000000000000000:ℚ) (25872362131,26092912047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65393909771/51394944000:ℚ) (16947710053117,16988584489544), powerIntervalFromScaled (32813390417/25697472000:ℚ) (17080160305369,17121962812914)⟩,⟨powerIntervalFromScaled (185938770925695751/1000000000000000000:ℚ) (862479797765,865496648351), powerIntervalFromScaled (215862093156146993/1000000000000000000:ℚ) (1071882882709,1075299108620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20467770879353,20534822829499), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20614498548343,20682705773823)⟩,⟨powerIntervalFromScaled (537944853549295751/1000000000000000000:ℚ) (4053096660415,4058315702239), powerIntervalFromScaled (571936389247046993/1000000000000000000:ℚ) (4431467878099,4436609885549)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15102325259455,15130781896013), powerIntervalFromScaled (248909732519/205579776000:ℚ) (15202137706777,15231240551353)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16175032117886741/1000000000000000000:ℚ) (24601762721,24813261761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (17080160305369,17121962812914), powerIntervalFromScaled (21953217299/17131648000:ℚ) (17213171026879,17255910285643)⟩,⟨powerIntervalFromScaled (37680159424639779/200000000000000000:ℚ) (879164790169,882215916157), powerIntervalFromScaled (218642005546886741/1000000000000000000:ℚ) (1092048927341,1095500329559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20614498548343,20682705773823), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20761795906909,20831167727661)⟩,⟨powerIntervalFromScaled (108366924284119779/200000000000000000:ℚ) (4095856384398,4101069159212), powerIntervalFromScaled (576167749748686741/1000000000000000000:ℚ) (4479304273449,4484433179355)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (248909732519/205579776000:ℚ) (15202137706777,15231240551353), powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (77388822685559/5000000000000000:ℚ) (23072305383,23272784202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21953217299/17131648000:ℚ) (17213171026879,17255910285643), powerIntervalFromScaled (826156537/642436800:ℚ) (17346742594974,17390427311076)⟩,⟨powerIntervalFromScaled (95377605748779513/500000000000000000:ℚ) (895213923433,898297591867), powerIntervalFromScaled (1106571517891559/5000000000000000:ℚ) (1111545015897,1115029920317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20761795906909,20831167727661), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20909663307063,20980209067621)⟩,⟨powerIntervalFromScaled (272808849750279513/500000000000000000:ℚ) (4137577960862,4142784007750), powerIntervalFromScaled (2901462396164059/5000000000000000:ℚ) (4526089851135,4531205239303)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664), powerIntervalFromScaled (250404881401/205579776000:ℚ) (15402834921845,15433246221560)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7325900325097427/500000000000000000:ℚ) (21300917362,21488450116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17346742594974,17390427311076), powerIntervalFromScaled (66325394023/51394944000:ℚ) (17480875385902,17525514291418)⟩,⟨powerIntervalFromScaled (96500830083044463/500000000000000000:ℚ) (910611669085,913726172915), powerIntervalFromScaled (111939303817997427/500000000000000000:ℚ) (1130354575071,1133871339232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20909663307063,20980209067621), powerIntervalFromScaled (962806773/685265920:ℚ) (21058101099892,21129830169332)⟩,⟨powerIntervalFromScaled (274646865687494463/500000000000000000:ℚ) (4178245724344,4183444636338), powerIntervalFromScaled (292155097713697427/500000000000000000:ℚ) (4571807844143,4576909357461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (250404881401/205579776000:ℚ) (15402834921845,15433246221560), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15503720096468,15534793671135)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13696746562024853/1000000000000000000:ℚ) (19308911597,19481632115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66325394023/51394944000:ℚ) (17480875385902,17525514291418), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17615569774838,17661171627742)⟩,⟨powerIntervalFromScaled (195139793083537611/1000000000000000000:ℚ) (925343214787,928486871829), powerIntervalFromScaled (226334542222724853/1000000000000000000:ℚ) (1148461707142,1152008719132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (21058101099892,21129830169332), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21207109635567,21280031407455)⟩,⟨powerIntervalFromScaled (552862364482537611/1000000000000000000:ℚ) (4217844408169,4223035830904), powerIntervalFromScaled (588220520194024853/1000000000000000000:ℚ) (4616441879451,4621529218570)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15503720096468,15534793671135), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15706564593399,15738978882107)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12810436894788719/500000000000000000:ℚ) (48075576630,48442611203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17615569774838,17661171627742), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17886644842111,17934198967008)⟩,⟨powerIntervalFromScaled (92782047023711281/500000000000000000:ℚ) (859949436581,862961049105), powerIntervalFromScaled (121180830282671373/500000000000000000:ℚ) (1268811820596,1272549814327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21207109635567,21280031407455), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21506840331565,21582175786751)⟩,⟨powerIntervalFromScaled (272359040060161281/500000000000000000:ℚ) (4127644523786,4132852227108), powerIntervalFromScaled (303579671269821373/500000000000000000:ℚ) (4834528613731,4839537964773)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15706564593399,15738978882107), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15910842632909,15944619280014)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29043871351391261/1000000000000000000:ℚ) (57710243695,58135701261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17886644842111,17934198967008), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18159970777007,18209512515084)⟩,⟨powerIntervalFromScaled (188964153519808739/1000000000000000000:ℚ) (882996684971,886055618532), powerIntervalFromScaled (24684270884718327/100000000000000000:ℚ) (1303126727657,1306916119203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21506840331565,21582175786751), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21808858178235,21886645183579)⟩,⟨powerIntervalFromScaled (550983702465208739/1000000000000000000:ℚ) (4196983583106,4202179017559), powerIntervalFromScaled (61455597569668327/100000000000000000:ℚ) (4920555798014,4925530495527)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15910842632909,15944619280014), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32988791880717303/1000000000000000000:ℚ) (69473854259,69967538897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18159970777007,18209512515084), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18435550543009,18487115440516)⟩,⟨powerIntervalFromScaled (191924022529082697/1000000000000000000:ℚ) (903214987256,906314725340), powerIntervalFromScaled (250884590531432937/1000000000000000000:ℚ) (1334323689242,1338158688408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21808858178235,21886645183579), powerIntervalFromScaled (9230075677/6424368000:ℚ) (22113165944389,22193442560827)⟩,⟨powerIntervalFromScaled (556812762651882697/1000000000000000000:ℚ) (4261815572748,4266998058884), powerIntervalFromScaled (621517302562532937/1000000000000000000:ℚ) (5001953234798,5006893170638)⟩⟩])

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140), powerIntervalFromScaled (1512547361/1209292800:ℚ) (16323705764177,16360272501698)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7491677414878691/200000000000000000:ℚ) (83599103059,84170961485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18435550543009,18487115440516), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18713387087084,18767010894405)⟩,⟨powerIntervalFromScaled (38888216984581309/200000000000000000:ℚ) (920521028468,923655179699), powerIntervalFromScaled (254484468919669573/1000000000000000000:ℚ) (1362303086285,1366178103109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (22113165944389,22193442560827), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22419766384643,22502570866377)⟩,⟨powerIntervalFromScaled (112440525012181309/200000000000000000:ℚ) (4322039182257,4327208381215), powerIntervalFromScaled (628040466116869573/1000000000000000000:ℚ) (5078606154915,5083511629816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512547361/1209292800:ℚ) (16323705764177,16360272501698), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16532294049165,16570288737918)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212276781264981/5000000000000000:ℚ) (100326958059,100986992648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18713387087084,18767010894405), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18993483339880,19049202010621)⟩,⟨powerIntervalFromScaled (982563880188519/5000000000000000:ℚ) (934841930947,938004207721), powerIntervalFromScaled (257639563702604853/1000000000000000000:ℚ) (1386974626914,1390884249426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22419766384643,22502570866377), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22728662239572,22814033033273)⟩,⟨powerIntervalFromScaled (2835753528968019/5000000000000000:ℚ) (4377559199800,4382715089873), powerIntervalFromScaled (634122665967804853/1000000000000000000:ℚ) (5150405697108,5155277397890)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16532294049165,16570288737918), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18761196480584229/250000000000000000:ℚ) (230021404264,231261095703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18993483339880,19049202010621), powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624)⟩,⟨powerIntervalFromScaled (42768535787290771/250000000000000000:ℚ) (763906581472,766711215022), powerIntervalFromScaled (289026326086665429/1000000000000000000:ℚ) (1639797038154,1644027012529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22728662239572,22814033033273), powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085)⟩,⟨powerIntervalFromScaled (136148008279590771/250000000000000000:ℚ) (4126253333165,4131461265756), powerIntervalFromScaled (671375019032765429/1000000000000000000:ℚ) (5596981137822,5601611509271)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17381062223890,17424990629234)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11132565084900347/125000000000000000:ℚ) (295181710052,296667126599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624), powerIntervalFromScaled (1179165737/856582400:ℚ) (20136523491383,20200985184786)⟩,⟨powerIntervalFromScaled (21450867780112153/125000000000000000:ℚ) (767374544408,770186939466), powerIntervalFromScaled (36693702227746549/125000000000000000:ℚ) (1677311481797,1681584027344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23987254135069,24083278465135)⟩,⟨powerIntervalFromScaled (68861923688374653/125000000000000000:ℚ) (4196003746581,4201199365838), powerIntervalFromScaled (85222368232109049/125000000000000000:ℚ) (5723764444167,5728316869685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17381062223890,17424990629234), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17814117245138,17861147165849)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105237457562858589/1000000000000000000:ℚ) (376420085605,378183279398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20136523491383,20200985184786), powerIntervalFromScaled (527069327/377904000:ℚ) (20721676850268,20790730994751)⟩,⟨powerIntervalFromScaled (170308669186441411/1000000000000000000:ℚ) (758932778059,761726240667), powerIntervalFromScaled (296252633731104101/1000000000000000000:ℚ) (1699855841845,1704153393086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23987254135069,24083278465135), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24630392820312,24731979545280)⟩,⟨powerIntervalFromScaled (555381733555041411/1000000000000000000:ℚ) (4245870537620,4251056339430), powerIntervalFromScaled (690377488784004101/1000000000000000000:ℚ) (5829216606543,5833701150050)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17814117245138,17861147165849), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (188036494123809063/1000000000000000000:ℚ) (876689620206,879735690308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20721676850268,20790730994751), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21919363315605,21998052142518)⟩,⟨powerIntervalFromScaled (102719466389190937/1000000000000000000:ℚ) (363372990102,365093420781), powerIntervalFromScaled (178972985692070529/500000000000000000:ℚ) (2239139585491,2243919341564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24630392820312,24731979545280), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25944461795768,26057652062733)⟩,⟨powerIntervalFromScaled (493591063393590937/1000000000000000000:ℚ) (3575628178073,3580871879836), powerIntervalFromScaled (381952981702820529/500000000000000000:ℚ) (6755126124983,6758903077014)⟩⟩])

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19604430783933,19664784338005)⟩,⟨powerIntervalFromScaled (1846523485038327/1000000000000000000:ℚ) (1042593550,1056303825), powerIntervalFromScaled (236981304298441889/1000000000000000000:ℚ) (1227991619536,1231666743645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21919363315605,21998052142518), powerIntervalFromScaled (1885184137/1284873600:ℚ) (23153704279245,23242637874553)⟩,⟨powerIntervalFromScaled (85191929201558111/1000000000000000000:ℚ) (276691565315,278109568855), powerIntervalFromScaled (355938830169761673/1000000000000000000:ℚ) (2220874097968,2225640839473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25944461795768,26057652062733), powerIntervalFromScaled (3387186643/2141456000:ℚ) (27295725374101,27421167380861)⟩,⟨powerIntervalFromScaled (487701777217858111/1000000000000000000:ℚ) (3513654532659,3518895015759), powerIntervalFromScaled (773791780800561673/1000000000000000000:ℚ) (6882837918640,6886502490164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19604430783933,19664784338005), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (147468460803462769/500000000000000000:ℚ) (1688870429137,1693155849240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (23153704279245,23242637874553), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (29995213962137231/500000000000000000:ℚ) (166007808678,166980081579), powerIntervalFromScaled (86588693093044103/250000000000000000:ℚ) (2134306922257,2139009038815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (27295725374101,27421167380861), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (237096268704937231/500000000000000000:ℚ) (3372786349000,3378013677110), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T32Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T32Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T32Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T32Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T32Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T32Pack4Fast.wy smallRowParametersB9T32Pack4Fast.wz smallRowParametersB9T32Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T33Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8649513273129/8000000000000:ℚ),(5323497273129/8000000000000:ℚ),(-341737/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1063129023650696209/1000000000000000000:ℚ) (10931267159789,10932656151261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (379754819/3212184000:ℚ) (91189814884,93157817494)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (978588104797096209/1000000000000000000:ℚ) (9689640493492,9690075802137)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037), powerIntervalFromScaled (1530954473/12848736000:ℚ) (92773536967,94768301196)⟩,⟨powerIntervalFromScaled (217769573353116113/250000000000000000:ℚ) (8178733293917,8181076628138), powerIntervalFromScaled (124668906605177571/125000000000000000:ℚ) (9961441135814,9961495972716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (1776981197/6424368000:ℚ) (591664250001,599317286574)⟩,⟨powerIntervalFromScaled (205155848718666113/250000000000000000:ℚ) (7497909472465,7500986627486), powerIntervalFromScaled (121951812068802571/125000000000000000:ℚ) (9646782041046,9647276361265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (91189814884,93157817494), powerIntervalFromScaled (3002232961/12848736000:ℚ) (408211055288,414189344908)⟩,⟨powerIntervalFromScaled (209784047260316113/250000000000000000:ℚ) (7745558678944,7748378689079), powerIntervalFromScaled (123529597523290071/125000000000000000:ℚ) (9829115631295,9829357036239)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (92773536967,94768301196), powerIntervalFromScaled (1515040877/8565824000:ℚ) (221228690345,225094506648)⟩,⟨powerIntervalFromScaled (973561664879778621/1000000000000000000:ℚ) (9617229463538,9617764316791), powerIntervalFromScaled (103114369101993903/100000000000000000:ℚ) (10456187579570,10456853180412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (591664250001,599317286574), powerIntervalFromScaled (1401204777/4282912000:ℚ) (856007180747,865624985079)⟩,⟨powerIntervalFromScaled (909508617036678621/1000000000000000000:ℚ) (8709578663484,8711293466068), powerIntervalFromScaled (98125461971653903/100000000000000000:ℚ) (9728123436838,9728505528647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (408211055288,414189344908), powerIntervalFromScaled (7487679607/25697472000:ℚ) (663445225655,671677042462)⟩,⟨powerIntervalFromScaled (928903411298378621/1000000000000000000:ℚ) (8981424877151,8982799795003), powerIntervalFromScaled (99959993918783903/100000000000000000:ℚ) (9994173162477,9994181462768)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (221228690345,225094506648), powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595)⟩,⟨powerIntervalFromScaled (249404914761669511/250000000000000000:ℚ) (9965346304856,9965395597631), powerIntervalFromScaled (1052152805500415623/1000000000000000000:ℚ) (10767494130572,10768630350132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (856007180747,865624985079), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490)⟩,⟨powerIntervalFromScaled (230205081439294511/250000000000000000:ℚ) (8867810474796,8869328887825), powerIntervalFromScaled (988674956460215623/1000000000000000000:ℚ) (9835464448386,9835696959643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (663445225655,671677042462), powerIntervalFromScaled (747574441/2141456000:ℚ) (987369338049,997815356592)⟩,⟨powerIntervalFromScaled (234904628286744511/250000000000000000:ℚ) (9132731327192,9133911973431), powerIntervalFromScaled (1007931151969415623/1000000000000000000:ℚ) (10115569855885,10115735717861)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595), powerIntervalFromScaled (265487967/1007744000:ℚ) (531530470221,538668053072)⟩,⟨powerIntervalFromScaled (509831616515273787/500000000000000000:ℚ) (10287284284845,10287700063710), powerIntervalFromScaled (261673346806960907/250000000000000000:ℚ) (10686323942294,10687336197601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1354193197594,1366556317284)⟩,⟨powerIntervalFromScaled (468437203304673787/500000000000000000:ℚ) (9093906741577,9095137579701), powerIntervalFromScaled (242610381071635907/250000000000000000:ℚ) (9572366375019,9572962513423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (987369338049,997815356592), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1175897318091,1187394392139)⟩,⟨powerIntervalFromScaled (477395299561923787/500000000000000000:ℚ) (9348324222914,9349221907522), powerIntervalFromScaled (247283857711735907/250000000000000000:ℚ) (9842137731657,9842360888414)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (531530470221,538668053072), powerIntervalFromScaled (7511550001/25697472000:ℚ) (668107203209,676375335752)⟩,⟨powerIntervalFromScaled (127453131291867291/125000000000000000:ℚ) (10286723967368,10287138924037), powerIntervalFromScaled (1046171316830273797/1000000000000000000:ℚ) (10678571902700,10679572364971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1354193197594,1366556317284), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608)⟩,⟨powerIntervalFromScaled (116391206856167291/125000000000000000:ℚ) (9012796096155,9014131030655), powerIntervalFromScaled (963905044092973797/1000000000000000000:ℚ) (9478594787656,9479318054682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1175897318091,1187394392139), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1382523061799,1395013527817)⟩,⟨powerIntervalFromScaled (118470153891054791/125000000000000000:ℚ) (9248242010898,9249271941465), powerIntervalFromScaled (981734632043273797/1000000000000000000:ℚ) (9735056015626,9735428497541)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (668107203209,676375335752), powerIntervalFromScaled (16506313687/51394944000:ℚ) (821874173535,831262208059)⟩,⟨powerIntervalFromScaled (126964914050911419/125000000000000000:ℚ) (10229459072439,10229790230396), powerIntervalFromScaled (1041886270134139909/1000000000000000000:ℚ) (10615011234827,10615915307251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1548145710116,1561329290608), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1756338253846,1770279172340)⟩,⟨powerIntervalFromScaled (115227201997398919/125000000000000000:ℚ) (8881803673098,8883304524018), powerIntervalFromScaled (953882419443439909/1000000000000000000:ℚ) (9335374823066,9336289704890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1382523061799,1395013527817), powerIntervalFromScaled (7463809213/17131648000:ℚ) (1607515065243,1620926930678)⟩,⟨powerIntervalFromScaled (117094105018173919/125000000000000000:ℚ) (9092187976158,9093421030833), powerIntervalFromScaled (970444684275139909/1000000000000000000:ℚ) (9572411777789,9573007854321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (821874173535,831262208059), powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813)⟩,⟨powerIntervalFromScaled (503988608365368773/500000000000000000:ℚ) (10116242306073,10116409138669), powerIntervalFromScaled (129234701858270371/125000000000000000:ℚ) (10496536264052,10497262123288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1756338253846,1770279172340), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318)⟩,⟨powerIntervalFromScaled (454492497490118773/500000000000000000:ℚ) (8702275723468,8703999491903), powerIntervalFromScaled (117553900854382871/125000000000000000:ℚ) (9144239551275,9145405274668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/17131648000:ℚ) (1607515065243,1620926930678), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1851126972379,1865374537382)⟩,⟨powerIntervalFromScaled (460901838586918773/500000000000000000:ℚ) (8881608047002,8883109143658), powerIntervalFromScaled (119414190711920371/125000000000000000:ℚ) (9355782992772,9356670760308)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813), powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820)⟩,⟨powerIntervalFromScaled (464232726226517907/500000000000000000:ℚ) (8975257396457,8976640156583), powerIntervalFromScaled (514187072703512769/500000000000000000:ℚ) (10415362721936,10415967579708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (464898241047662769/500000000000000000:ℚ) (8994005508678,8995364410920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1851126972379,1865374537382), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (471288651381162769/500000000000000000:ℚ) (9174651369196,9175777558105)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3027054723468,3043541802030)⟩,⟨powerIntervalFromScaled (823335819797/1000000000000:ℚ) (7534036148905,7537076508393), powerIntervalFromScaled (476815603840682093/500000000000000000:ℚ) (9331793880641,9332713513561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (51477517/75580800:ℚ) (4295892782762,4312423188224)⟩,⟨powerIntervalFromScaled (13602493773/19531250000:ℚ) (5904023592947,5908458331468), powerIntervalFromScaled (418958823461832093/500000000000000000:ℚ) (7729180584803,7732017953085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (2978362567/4282912000:ℚ) (4497016802558,4513382348969)⟩,⟨powerIntervalFromScaled (6763517651031/10000000000000:ℚ) (5657517193130,5662110851780), powerIntervalFromScaled (418958823461832093/500000000000000000:ℚ) (7729180584803,7732017953085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3027054723468,3043541802030), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919)⟩,⟨powerIntervalFromScaled (85831921261054629/125000000000000000:ℚ) (5783494637657,5788008949941), powerIntervalFromScaled (439572244657726213/500000000000000000:ℚ) (8289283575987,8291499956905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4295892782762,4312423188224), powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622)⟩,⟨powerIntervalFromScaled (69419055277267129/125000000000000000:ℚ) (4245544358852,4250730227600), powerIntervalFromScaled (376130341693026213/500000000000000000:ℚ) (6605650053818,6609554166820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/4282912000:ℚ) (4497016802558,4513382348969), powerIntervalFromScaled (306420629/377904000:ℚ) (6304640449383,6317873979072)⟩,⟨powerIntervalFromScaled (63440946234142129/125000000000000000:ℚ) (3723628309012,3728873553475), powerIntervalFromScaled (366074140703226213/500000000000000000:ℚ) (6349976648752,6354087040974)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6320541071497,6333735458714)⟩,⟨powerIntervalFromScaled (547730779593684377/1000000000000000000:ℚ) (4160939628122,4166141645605), powerIntervalFromScaled (808284612098721379/1000000000000000000:ℚ) (7334258851912,7337499566181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7611670101752,7621117977136)⟩,⟨powerIntervalFromScaled (418992527751484377/1000000000000000000:ℚ) (2816422005904,2821511721120), powerIntervalFromScaled (676778955964121379/1000000000000000000:ℚ) (5662722956115,5667313414456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6304640449383,6317873979072), powerIntervalFromScaled (11901515071/12848736000:ℚ) (8449520404932,8455993503228)⟩,⟨powerIntervalFromScaled (335504975142284377/1000000000000000000:ℚ) (2037619787221,2042243793617), powerIntervalFromScaled (628844839517121379/1000000000000000000:ℚ) (5088083531142,5092984630318)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6320541071497,6333735458714), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449)⟩,⟨powerIntervalFromScaled (51320834547547429/125000000000000000:ℚ) (2734302580403,2739359393612), powerIntervalFromScaled (185692692329558887/250000000000000000:ℚ) (6484617968970,6488621521893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7611670101752,7621117977136), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (36467330921959929/125000000000000000:ℚ) (1662260067423,1666515678007), powerIntervalFromScaled (153414466573183887/250000000000000000:ℚ) (4910084908879,4915063939542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11901515071/12848736000:ℚ) (8449520404932,8455993503228), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859)⟩,⟨powerIntervalFromScaled (20493315717422429/125000000000000000:ℚ) (717990595252,720690306011), powerIntervalFromScaled (132468208993683887/250000000000000000:ℚ) (3964812376000,3970042315983)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10957674720782,10962251631644)⟩,⟨powerIntervalFromScaled (276892628016303791/1000000000000000000:ℚ) (1540490631166,1544601925889), powerIntervalFromScaled (341872286851470487/500000000000000000:ℚ) (5747817577439,5752354761125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549)⟩,⟨powerIntervalFromScaled (175108133525803791/1000000000000000000:ℚ) (790285639113,793148752881), powerIntervalFromScaled (282213805341420487/500000000000000000:ℚ) (4346977179006,4352140524909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10936306656377,10940777125859), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13766550078073,13786658673567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (218465612776320487/500000000000000000:ℚ) (2993768011565,2998917263526)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10957674720782,10962251631644), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498)⟩,⟨powerIntervalFromScaled (73785498728002573/500000000000000000:ℚ) (615955617604,618406720166), powerIntervalFromScaled (158126679690159229/250000000000000000:ℚ) (5131298849796,5136179678365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549), powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227)⟩,⟨powerIntervalFromScaled (35673801441552573/500000000000000000:ℚ) (213701873674,214876142271), powerIntervalFromScaled (132811980401309229/250000000000000000:ℚ) (3979808686238,3985036970790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13766550078073,13786658673567), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87904795757884229/250000000000000000:ℚ) (2181723738890,2186461860970)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578)⟩,⟨powerIntervalFromScaled (3043465512353451/125000000000000000:ℚ) (44635599549,44981129750), powerIntervalFromScaled (590371873211309063/1000000000000000000:ℚ) (4641056191581,4646135450707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514615559767009063/1000000000000000000:ℚ) (3799618130376,3804860888635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20504549067520,20571890141237)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (41330014183384049/125000000000000000:ℚ) (1994725711940,1999312988407)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18711925073639,18765537996786)⟩,⟨powerIntervalFromScaled (91771157606938327/1000000000000000000:ℚ) (308358608719,309891049397), powerIntervalFromScaled (408653884521141889/1000000000000000000:ℚ) (2715766642224,2720815546185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909)⟩,⟨powerIntervalFromScaled (69505152994638327/1000000000000000000:ℚ) (205711061195,206852653417), powerIntervalFromScaled (366577232903141889/1000000000000000000:ℚ) (2318218120686,2323051792751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20504549067520,20571890141237), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22418153528012,22500944661296)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (281769508844061673/1000000000000000000:ℚ) (1580170822256,1584330601933)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18711925073639,18765537996786), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (192093746318162769/500000000000000000:ℚ) (2482200912199,2487134273182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (181043307674462769/500000000000000000:ℚ) (2276968270146,2281774306299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22418153528012,22500944661296), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86588693093044103/250000000000000000:ℚ) (2134306922257,2139009038815)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T33Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T33Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2953011445098,2969429480909)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43671378545709049/125000000000000000:ℚ) (2161434545220,2166157442644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (120138137/321218400:ℚ) (1149045040584,1160401409980)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (49037531/100380750:ℚ) (2067911511600,2082778899645)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54191120964221549/125000000000000000:ℚ) (2959872281893,2965011340337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2953011445098,2969429480909), powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716)⟩,⟨powerIntervalFromScaled (20585729522390771/250000000000000000:ℚ) (263316712410,264684857431), powerIntervalFromScaled (586961064309496209/1000000000000000000:ℚ) (4602051100787,4607143077345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1149045040584,1160401409980), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (72325813919390771/250000000000000000:ℚ) (1642086132036,1646318738855), powerIntervalFromScaled (767357704760896209/1000000000000000000:ℚ) (6799632867671,6803371042758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2067911511600,2082778899645), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (39778834652415771/250000000000000000:ℚ) (687380172087,690007620366), powerIntervalFromScaled (675471057659296209/1000000000000000000:ℚ) (5646789599160,5651389831215)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4852171832581,4868147575990)⟩,⟨powerIntervalFromScaled (98435091483266113/250000000000000000:ℚ) (2572612035108,2577593684720), powerIntervalFromScaled (125403927000362687/250000000000000000:ℚ) (3660616991975,3665862624078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (713423611/1284873600:ℚ) (2740763484541,2756936027639)⟩,⟨powerIntervalFromScaled (151215380192041113/250000000000000000:ℚ) (4807900605139,4812920242388), powerIntervalFromScaled (177122041428987687/250000000000000000:ℚ) (6053287790631,6057619135444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4140150871398,4156779648993)⟩,⟨powerIntervalFromScaled (116219289658191113/250000000000000000:ℚ) (3276708791364,3281922358089), powerIntervalFromScaled (144605426766387687/250000000000000000:ℚ) (4504851356273,4509972966684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4852171832581,4868147575990), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918)⟩,⟨powerIntervalFromScaled (82455774880478619/200000000000000000:ℚ) (2750928146085,2755991900969), powerIntervalFromScaled (64017322302077571/125000000000000000:ℚ) (3773007913829,3778251791329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2740763484541,2756936027639), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (125314187349458619/200000000000000000:ℚ) (5061306016475,5066219413895), powerIntervalFromScaled (90409926652577571/125000000000000000:ℚ) (6238243399134,6242439370175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4140150871398,4156779648993), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4649170941872,4665384522001)⟩,⟨powerIntervalFromScaled (95335806038818619/200000000000000000:ℚ) (3398578467300,3403808820921), powerIntervalFromScaled (72917584316865071/125000000000000000:ℚ) (4560762388344,4565867313734)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5522900424689,5537824398536)⟩,⟨powerIntervalFromScaled (442288675690978621/1000000000000000000:ℚ) (3047387315138,3052551577486), powerIntervalFromScaled (490656463248162577/1000000000000000000:ℚ) (3544704580176,3549946868893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3366127820522,3382828723990)⟩,⟨powerIntervalFromScaled (657788243145578621/1000000000000000000:ℚ) (5432758529726,5437483770721), powerIntervalFromScaled (705074200712962577/1000000000000000000:ℚ) (6010846763702,6015208045893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4649170941872,4665384522001), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4915792849570,4931686040944)⟩,⟨powerIntervalFromScaled (502902511450178621/1000000000000000000:ℚ) (3674303609052,3679549287437), powerIntervalFromScaled (555145298798062577/1000000000000000000:ℚ) (4243237901548,4248424242603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5522900424689,5537824398536), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984)⟩,⟨powerIntervalFromScaled (44175684246951873/100000000000000000:ℚ) (3042051207328,3047214036510), powerIntervalFromScaled (48813100224773903/100000000000000000:ℚ) (3518159831162,3523400600423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3366127820522,3382828723990), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099)⟩,⟨powerIntervalFromScaled (65820852865801873/100000000000000000:ℚ) (5437815479319,5442537903385), powerIntervalFromScaled (70380826266443903/100000000000000000:ℚ) (5995132945232,5999505203678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4915792849570,4931686040944), powerIntervalFromScaled (190739977/256974720:ℚ) (5190544439879,5206038799017)⟩,⟨powerIntervalFromScaled (49830306356621873/100000000000000000:ℚ) (3625457024367,3630702202656), powerIntervalFromScaled (54884175975963903/100000000000000000:ℚ) (4173238864229,4178438685195)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984), powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085)⟩,⟨powerIntervalFromScaled (109589143899419511/250000000000000000:ℚ) (3008004284649,3013157654430), powerIntervalFromScaled (120693183861140939/250000000000000000:ℚ) (3462047526316,3467284141665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099), powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827)⟩,⟨powerIntervalFromScaled (163875631480869511/250000000000000000:ℚ) (5405282216121,5410022645228), powerIntervalFromScaled (174863319400690939/250000000000000000:ℚ) (5941174052206,5945583554050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5190544439879,5206038799017), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5473466009906,5488480704433)⟩,⟨powerIntervalFromScaled (122637994590719511/250000000000000000:ℚ) (3543605115085,3548847346505), powerIntervalFromScaled (134855414936265939/250000000000000000:ℚ) (4069314435105,4074531175286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796)⟩,⟨powerIntervalFromScaled (27008007208886801/62500000000000000:ℚ) (2945951196810,2951085908825), powerIntervalFromScaled (474627765969715623/1000000000000000000:ℚ) (3377296478923,3382524356306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268)⟩,⟨powerIntervalFromScaled (40606754955936801/62500000000000000:ℚ) (5335823979847,5340601914186), powerIntervalFromScaled (692052733747415623/1000000000000000000:ℚ) (5849831870128,5854302824120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5473466009906,5488480704433), powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782)⟩,⟨powerIntervalFromScaled (29980477065224301/62500000000000000:ℚ) (3429868595416,3435102245212), powerIntervalFromScaled (526929073544315623/1000000000000000000:ℚ) (3932768241567,3938001447646)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530)⟩,⟨powerIntervalFromScaled (211557650442373787/500000000000000000:ℚ) (2856879621376,2861984285057), powerIntervalFromScaled (115936682424585907/250000000000000000:ℚ) (3265109053141,3270320689094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130)⟩,⟨powerIntervalFromScaled (320433350112373787/500000000000000000:ℚ) (5230386494011,5235218894637), powerIntervalFromScaled (170413681948660907/250000000000000000:ℚ) (5722245466395,5726798849623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6063976411831,6077779908767)⟩,⟨powerIntervalFromScaled (232876023730523787/500000000000000000:ℚ) (3285695187923,3290910210188), powerIntervalFromScaled (127853164238285907/250000000000000000:ℚ) (3765220453858,3770464608406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023)⟩,⟨powerIntervalFromScaled (51420791075979791/125000000000000000:ℚ) (2742063328804,2747123400240), powerIntervalFromScaled (450185873486373797/1000000000000000000:ℚ) (3126967067152,3132151135343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443)⟩,⟨powerIntervalFromScaled (78628040220729791/125000000000000000:ℚ) (5090199002254,5095099121279), powerIntervalFromScaled (668313038858173797/1000000000000000000:ℚ) (5559837470533,5564489907266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6063976411831,6077779908767), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6371642069541,6384709435896)⟩,⟨powerIntervalFromScaled (56098955040067291/125000000000000000:ℚ) (3112870737119,3118051509504), powerIntervalFromScaled (492926722669273797/1000000000000000000:ℚ) (3568620260272,3573863675324)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7007772217189,7019107375754)⟩,⟨powerIntervalFromScaled (49616849454723919/125000000000000000:ℚ) (2603070413649,2608067302933), powerIntervalFromScaled (434008600554739909/1000000000000000000:ℚ) (2964643398084,2969783924666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4830128480700,4846131945817)⟩,⟨powerIntervalFromScaled (76779042328936419/125000000000000000:ℚ) (4916781768319,4921758031293), powerIntervalFromScaled (652088669908039909/1000000000000000000:ℚ) (5364326117229,5369088816158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6371642069541,6384709435896), powerIntervalFromScaled (713423611/856582400:ℚ) (6687631418660,6699872624288)⟩,⟨powerIntervalFromScaled (53607283848048919/125000000000000000:ℚ) (2913537039470,2918661267057), powerIntervalFromScaled (471532783500939909/1000000000000000000:ℚ) (3345265295112,3350489084875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7007772217189,7019107375754), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957)⟩,⟨powerIntervalFromScaled (189940598708168773/500000000000000000:ℚ) (2441777871471,2446688133605), powerIntervalFromScaled (51910976312595371/125000000000000000:ℚ) (2780221547255,2785297185035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4830128480700,4846131945817), powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589)⟩,⟨powerIntervalFromScaled (298274550776568773/500000000000000000:ℚ) (4711959365638,4717014313925), powerIntervalFromScaled (79131523018707871/125000000000000000:ℚ) (5137745905464,5142623665432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/856582400:ℚ) (6687631418660,6699872624288), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7011981168430,7023303966756)⟩,⟨powerIntervalFromScaled (203005367118218773/500000000000000000:ℚ) (2690218301906,2695256008589), powerIntervalFromScaled (55912736294207871/125000000000000000:ℚ) (3097830772342,3103007927966)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7822958057975,7831693435919)⟩,⟨powerIntervalFromScaled (166325711671567907/500000000000000000:ℚ) (2012424978897,2017027568950), powerIntervalFromScaled (79550624310104219/200000000000000000:ℚ) (2610891082723,2615891802817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5671125920345,5685765911661)⟩,⟨powerIntervalFromScaled (273622087884467907/500000000000000000:ℚ) (4155556208380,4160759170999), powerIntervalFromScaled (122986184785044219/200000000000000000:ℚ) (4924929317577,4929902195804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7011981168430,7023303966756), powerIntervalFromScaled (1899994559/2141456000:ℚ) (7685905562549,7695106094183)⟩,⟨powerIntervalFromScaled (173155078758367907/500000000000000000:ℚ) (2133906471626,2138608277755), powerIntervalFromScaled (84792370518944219/200000000000000000:ℚ) (2865209363107,2870317002734)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7822958057975,7831693435919), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (7126270739659363/25000000000000000:ℚ) (1607046290122,1611238099047), powerIntervalFromScaled (172697097101362769/500000000000000000:ℚ) (2125690246340,2130385659576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5671125920345,5685765911661), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (12411681412436863/25000000000000000:ℚ) (3606017881249,3611262600357), powerIntervalFromScaled (280288703982862769/500000000000000000:ℚ) (4303851937932,4309025276320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/2141456000:ℚ) (7685905562549,7695106094183), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (7126270739659363/25000000000000000:ℚ) (1607046290122,1611238099047), powerIntervalFromScaled (179549721872662769/500000000000000000:ℚ) (2249657670285,2254444824219)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9601278887448,9603054798862)⟩,⟨powerIntervalFromScaled (836922600569/5000000000000:ℚ) (740026698051,742777271022), powerIntervalFromScaled (150094782726332093/500000000000000000:ℚ) (1732859862479,1737193253338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7576495736965,7586059665840)⟩,⟨powerIntervalFromScaled (46135504177/125000000000:ℚ) (2341345788448,2346194496122), powerIntervalFromScaled (256134379944582093/500000000000000000:ℚ) (3774404993505,3779648818877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1066432811/1070728000:ℚ) (9911960103022,9912358525594)⟩,⟨powerIntervalFromScaled (682270737203/5000000000000:ℚ) (549545323814,551821852743), powerIntervalFromScaled (150094782726332093/500000000000000000:ℚ) (1732859862479,1737193253338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9601278887448,9603054798862), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265)⟩,⟨powerIntervalFromScaled (6190658356729629/125000000000000000:ℚ) (125561743547,126347394338), powerIntervalFromScaled (110861036458726213/500000000000000000:ℚ) (1114529445222,1118019434813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7576495736965,7586059665840), powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101)⟩,⟨powerIntervalFromScaled (29669163308779629/125000000000000000:ℚ) (1230800472052,1234479983559), powerIntervalFromScaled (212100193982876213/500000000000000000:ℚ) (2867557831470,2872666303886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1070728000:ℚ) (9911960103022,9912358525594), powerIntervalFromScaled (429021187/401523000:ℚ) (11561191757257,11568852599727)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (95326975680026213/500000000000000000:ℚ) (894521801113,897604074677)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (169945033427121379/1000000000000000000:ℚ) (756573561192,759361708844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019)⟩,⟨powerIntervalFromScaled (121936461063184377/1000000000000000000:ℚ) (466490696336,468532543962), powerIntervalFromScaled (357772088108821379/1000000000000000000:ℚ) (2237555349428,2242333985137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11561191757257,11568852599727), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13348720247956,13366337265974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (155529401132315623/1000000000000000000:ℚ) (664931812488,667505033690)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899), powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16970529845081381/200000000000000000:ℚ) (275087925188,276500000399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929)⟩,⟨powerIntervalFromScaled (14352877441547429/125000000000000000:ℚ) (427384182097,429308415076), powerIntervalFromScaled (50654273179501381/200000000000000000:ℚ) (1352854139862,1356715734838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13348720247956,13366337265974), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14295043060772,14318386371162)⟩,⟨powerIntervalFromScaled (4541901437958619/200000000000000000:ℚ) (40329015756,40647084111), powerIntervalFromScaled (21726799848865071/125000000000000000:ℚ) (781795097310,784639527523)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42606381316281279/1000000000000000000:ℚ) (100847233225,101509942470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11856109971586,11865330909569)⟩,⟨powerIntervalFromScaled (31027679485212313/250000000000000000:ℚ) (478656074252,480733535045), powerIntervalFromScaled (199745184997881279/1000000000000000000:ℚ) (957324366999,960530168134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14295043060772,14318386371162), powerIntervalFromScaled (614351017/513949440:ℚ) (14781436558436,14807836331335)⟩,⟨powerIntervalFromScaled (87253133430218721/1000000000000000000:ℚ) (286496554370,287950518663), powerIntervalFromScaled (42534956058937687/250000000000000000:ℚ) (757837049781,760628045185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9541803249983887/250000000000000000:ℚ) (85913322840,86497646076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11856109971586,11865330909569), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (2197717559310753/20000000000000000:ℚ) (400881303036,402722945361), powerIntervalFromScaled (47303469827333887/250000000000000000:ℚ) (884696965556,887759355867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14781436558436,14807836331335), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (25829694843916113/250000000000000000:ℚ) (366465261909,368195887481), powerIntervalFromScaled (3799914139721247/20000000000000000:ℚ) (890026734227,893099930011)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (41491844625196209/1000000000000000000:ℚ) (97027647609,97670630152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12744301357188,12758420962783)⟩,⟨powerIntervalFromScaled (97275694902403791/1000000000000000000:ℚ) (335664851969,337292213546), powerIntervalFromScaled (90164754909802169/500000000000000000:ℚ) (824842971352,827780799415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15780816097385,15813724175141)⟩,⟨powerIntervalFromScaled (58877135988897831/500000000000000000:ℚ) (443368777456,445341677550), powerIntervalFromScaled (208254626333396209/1000000000000000000:ℚ) (1017303798580,1020622074007)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14316666474502,14340144068564)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25879598947042527/1000000000000000000:ℚ) (48784360946,49155781639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12744301357188,12758420962783), powerIntervalFromScaled (28939349189/25697472000:ℚ) (12971804817332,12987225727172)⟩,⟨powerIntervalFromScaled (109412235192157473/1000000000000000000:ℚ) (398366850323,400200529319), powerIntervalFromScaled (30796290083051577/200000000000000000:ℚ) (655313950554,657863609327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15780816097385,15813724175141), powerIntervalFromScaled (125027083/100774400:ℚ) (16036219501310,16070838284459)⟩,⟨powerIntervalFromScaled (29934004720888423/200000000000000000:ℚ) (628758780998,631242327121), powerIntervalFromScaled (198949020536542527/1000000000000000000:ℚ) (951771254570,954966376075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14316666474502,14340144068564), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (269613784687357/10000000000000000:ℚ) (51782852573,52172667753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28939349189/25697472000:ℚ) (12971804817332,12987225727172), powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341)⟩,⟨powerIntervalFromScaled (1047770323670643/10000000000000000:ℚ) (374023606093,375778994336), powerIntervalFromScaled (150368141013805197/1000000000000000000:ℚ) (633035257880,635529557359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (16036219501310,16070838284459), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16293852547890,16330215915370)⟩,⟨powerIntervalFromScaled (156073327383994803/1000000000000000000:ℚ) (668321796182,670903274861), powerIntervalFromScaled (2064194995358357/10000000000000000:ℚ) (1004272351868,1007566630400)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14706645101497,14732570043719)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6885862307985317/250000000000000000:ℚ) (53419267204,53819015144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13433382056778,13451499131851)⟩,⟨powerIntervalFromScaled (25140910488714683/250000000000000000:ℚ) (352317809635,354001482599), powerIntervalFromScaled (73589561497336587/500000000000000000:ℚ) (613574513261,616019540348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16293852547890,16330215915370), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16553718322315,16591860364910)⟩,⟨powerIntervalFromScaled (81028202303063413/500000000000000000:ℚ) (705965024509,708636573125), powerIntervalFromScaled (53368120337760317/250000000000000000:ℚ) (1054642630043,1058028354175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14706645101497,14732570043719), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13811174022100169/500000000000000000:ℚ) (53642306006,54043402139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13433382056778,13451499131851), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13667462486456,13686974872594)⟩,⟨powerIntervalFromScaled (48387675056999831/500000000000000000:ℚ) (333152926829,334771693298), powerIntervalFromScaled (144417420161886197/1000000000000000000:ℚ) (596876158932,599278205746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16553718322315,16591860364910), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16815819891711,16855774911044)⟩,⟨powerIntervalFromScaled (167616206391813803/1000000000000000000:ℚ) (741519204327,744273187994), powerIntervalFromScaled (110052326865500169/500000000000000000:ℚ) (1102706466626,1106176243826)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15102325259455,15130781896013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1087787635291339/40000000000000000:ℚ) (52436862206,52830655879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13667462486456,13686974872594), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13903741854159,13924681335107)⟩,⟨powerIntervalFromScaled (3736614608332661/40000000000000000:ℚ) (316438773976,317999649633), powerIntervalFromScaled (142085985740404249/1000000000000000000:ℚ) (582892332558,585257873343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16815819891711,16855774911044), powerIntervalFromScaled (32813390417/25697472000:ℚ) (17080160305369,17121962812914)⟩,⟨powerIntervalFromScaled (172749754785095751/1000000000000000000:ℚ) (774829638372,777658642733), powerIntervalFromScaled (9052511302895339/40000000000000000:ℚ) (1148300881747,1151847626882)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15102325259455,15130781896013), powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26257169048986741/1000000000000000000:ℚ) (49824538929,50202369810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13903741854159,13924681335107), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894)⟩,⟨powerIntervalFromScaled (90486821628013259/1000000000000000000:ℚ) (302092734734,303602917087), powerIntervalFromScaled (70093852887220487/500000000000000000:ℚ) (571583599080,573919267393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (17080160305369,17121962812914), powerIntervalFromScaled (826156537/642436800:ℚ) (17346742594974,17390427311076)⟩,⟨powerIntervalFromScaled (88727069673279513/500000000000000000:ℚ) (805755151071,808651971806), powerIntervalFromScaled (232093708090186741/1000000000000000000:ℚ) (1191274749971,1194891671508)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15503720096468,15534793671135)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12403272803847427/500000000000000000:ℚ) (45866070983,46219335451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14382910472438,14406800381731)⟩,⟨powerIntervalFromScaled (43996391666352573/500000000000000000:ℚ) (290041010304,291507855260), powerIntervalFromScaled (138725402283062389/1000000000000000000:ℚ) (562919639131,565232205306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17346742594974,17390427311076), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17615569774838,17661171627742)⟩,⟨powerIntervalFromScaled (181726513990737611/1000000000000000000:ℚ) (834167247711,837124877353), powerIntervalFromScaled (118722170634197427/500000000000000000:ℚ) (1231488148887,1235168733144)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15503720096468,15534793671135), powerIntervalFromScaled (83966676761/68526592000:ℚ) (15604963252915,15636704485964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3503925970426411/250000000000000000:ℚ) (19967346440,20144994200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14382910472438,14406800381731), powerIntervalFromScaled (20302007399/17131648000:ℚ) (14504082051447,14528729778420)⟩,⟨powerIntervalFromScaled (49092629146728627/500000000000000000:ℚ) (340246330366,341889299414), powerIntervalFromScaled (31524166571176411/250000000000000000:ℚ) (489853236294,491963085076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17615569774838,17661171627742), powerIntervalFromScaled (66791136149/51394944000:ℚ) (17750826135890,17797399719995)⟩,⟨powerIntervalFromScaled (49292315988823589/250000000000000000:ℚ) (939394448354,942565600206), powerIntervalFromScaled (114340867932021373/500000000000000000:ℚ) (1165851175561,1169426852873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (83966676761/68526592000:ℚ) (15604963252915,15636704485964), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15706564593399,15738978882107)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7748279072438719/500000000000000000:ℚ) (23113124145,23313898925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20302007399/17131648000:ℚ) (14504082051447,14528729778420), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970)⟩,⟨powerIntervalFromScaled (97378086685450333/1000000000000000000:ℚ) (336179627074,337808746744), powerIntervalFromScaled (62792339145838719/500000000000000000:ℚ) (486958789010,489060300945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66791136149/51394944000:ℚ) (17750826135890,17797399719995), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17886644842111,17934198967008)⟩,⟨powerIntervalFromScaled (99544865076311281/500000000000000000:ℚ) (952751943422,955948954323), powerIntervalFromScaled (230919821018349667/1000000000000000000:ℚ) (1182508391933,1186111180278)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15706564593399,15738978882107), powerIntervalFromScaled (50679035833/41115955200:ℚ) (15808524319649,15841617075111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17107172238646693/1000000000000000000:ℚ) (26693793440,26920146719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14748083337513,14774271144500)⟩,⟨powerIntervalFromScaled (9668142821121673/100000000000000000:ℚ) (332682062193,334299214487), powerIntervalFromScaled (125183010958146693/1000000000000000000:ℚ) (484691790676,486786755839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17886644842111,17934198967008), powerIntervalFromScaled (896758377/685265920:ℚ) (18023026265499,18071569766499)⟩,⟨powerIntervalFromScaled (200900852632553307/1000000000000000000:ℚ) (965402946657,968624202306), powerIntervalFromScaled (23304843398868327/100000000000000000:ℚ) (1198419404278,1202047776356)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (50679035833/41115955200:ℚ) (15808524319649,15841617075111), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15910842632909,15944619280014)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18847898726391261/1000000000000000000:ℚ) (30740559690,30994993419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14748083337513,14774271144500), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14870913844940,14897883968829)⟩,⟨powerIntervalFromScaled (96095639787386711/1000000000000000000:ℚ) (329750009077,331357088479), powerIntervalFromScaled (124891996939991261/1000000000000000000:ℚ) (483051389447,485141607916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (896758377/685265920:ℚ) (18023026265499,18071569766499), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18159970777007,18209512515084)⟩,⟨powerIntervalFromScaled (202602295858608739/1000000000000000000:ℚ) (977335366350,980579272679), powerIntervalFromScaled (235067214838113289/1000000000000000000:ℚ) (1213570886480,1217223340715)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15910842632909,15944619280014), powerIntervalFromScaled (254890328047/205579776000:ℚ) (16013519733942,16047985711349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20719086684793613/1000000000000000000:ℚ) (35284995212,35570053623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14870913844940,14897883968829), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14994298126828,15022058788479)⟩,⟨powerIntervalFromScaled (95621074672267063/1000000000000000000:ℚ) (327380637753,328979550105), powerIntervalFromScaled (124711965481693613/1000000000000000000:ℚ) (482037453075,484124733621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18159970777007,18209512515084), powerIntervalFromScaled (3983683553/3023232000:ℚ) (18297478746550,18348027608281)⟩,⟨powerIntervalFromScaled (204193727725006387/1000000000000000000:ℚ) (988537762338,991802744248), powerIntervalFromScaled (236975807307932937/1000000000000000000:ℚ) (1227950128854,1231625188086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (254890328047/205579776000:ℚ) (16013519733942,16047985711349), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22721081777417303/1000000000000000000:ℚ) (40358959944,40677221444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14994298126828,15022058788479), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688)⟩,⟨powerIntervalFromScaled (95258082544268777/1000000000000000000:ℚ) (325571938668,327164600074), powerIntervalFromScaled (124643242488817303/1000000000000000000:ℚ) (481650581658,483736740425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983683553/3023232000:ℚ) (18297478746550,18348027608281), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18435550543009,18487115440516)⟩,⟨powerIntervalFromScaled (205674819483382697/1000000000000000000:ℚ) (998999337138,1002283837197), powerIntervalFromScaled (238773858738531223/1000000000000000000:ℚ) (1241545029736,1245241239885)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140), powerIntervalFromScaled (1512547361/1209292800:ℚ) (16323705764177,16360272501698)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7491677414878691/200000000000000000:ℚ) (83599103059,84170961485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15367777584448,15397959455366)⟩,⟨powerIntervalFromScaled (82420674984230427/1000000000000000000:ℚ) (263678981477,265048489543), powerIntervalFromScaled (27458062269618691/200000000000000000:ℚ) (554457356654,556747174555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18435550543009,18487115440516), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18713387087084,18767010894405)⟩,⟨powerIntervalFromScaled (38888216984581309/200000000000000000:ℚ) (920521028468,923655179699), powerIntervalFromScaled (254484468919669573/1000000000000000000:ℚ) (1362303086285,1366178103109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512547361/1209292800:ℚ) (16323705764177,16360272501698), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16532294049165,16570288737918)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212276781264981/5000000000000000:ℚ) (100326958059,100986992648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15367777584448,15397959455366), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402)⟩,⟨powerIntervalFromScaled (82142875319295147/1000000000000000000:ℚ) (262385431838,263750069623), powerIntervalFromScaled (690240871129481/5000000000000000:ℚ) (558921230555,561223071043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18713387087084,18767010894405), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18993483339880,19049202010621)⟩,⟨powerIntervalFromScaled (982563880188519/5000000000000000:ℚ) (934841930947,938004207721), powerIntervalFromScaled (257639563702604853/1000000000000000000:ℚ) (1386974626914,1390884249426)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16532294049165,16570288737918), powerIntervalFromScaled (130061674567/102789888000:ℚ) (16742322263346,16781766986130)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5997793558966477/125000000000000000:ℚ) (119904535300,120662714603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15873526991931,15907053871321)⟩,⟨powerIntervalFromScaled (82316654843634571/1000000000000000000:ℚ) (263194387329,264562071939), powerIntervalFromScaled (17407219044378977/125000000000000000:ℚ) (566068941500,568389927063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18993483339880,19049202010621), powerIntervalFromScaled (11558786307/8565824000:ℚ) (19275842215934,19333691906015)⟩,⟨powerIntervalFromScaled (24767072574971023/125000000000000000:ℚ) (946115074719,949299270824), powerIntervalFromScaled (260347148625765429/1000000000000000000:ℚ) (1408257165354,1412196136434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (130061674567/102789888000:ℚ) (16742322263346,16781766986130), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13510491126059229/250000000000000000:ℚ) (142583589065,143449758806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15873526991931,15907053871321), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907)⟩,⟨powerIntervalFromScaled (82944665074573157/1000000000000000000:ℚ) (266124315439,267503005555), powerIntervalFromScaled (35230372911434229/250000000000000000:ℚ) (575946787282,578294018662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (19275842215934,19333691906015), powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624)⟩,⟨powerIntervalFromScaled (49827507688640771/250000000000000000:ℚ) (954287984816,957487952159), powerIntervalFromScaled (262604549297126843/1000000000000000000:ℚ) (1426078569008,1430041762413)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847), powerIntervalFromScaled (43852274483/34263296000:ℚ) (17166704783724,17209116256842)⟩,⟨powerIntervalFromScaled (704659371553451/125000000000000000:ℚ) (5298588428,5355844450), powerIntervalFromScaled (60636758706356617/1000000000000000000:ℚ) (168619445948,169603242275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16388187064896,16425193926454)⟩,⟨powerIntervalFromScaled (10503688501403451/125000000000000000:ℚ) (271209437709,272607119520), powerIntervalFromScaled (143041792720956617/1000000000000000000:ℚ) (588612642336,590993173785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19560466613863,19620483680624), powerIntervalFromScaled (35142101047/25697472000:ℚ) (19847359416560,19909580417876)⟩,⟨powerIntervalFromScaled (200030704213743383/1000000000000000000:ℚ) (959318280790,962527905344), powerIntervalFromScaled (33051142641371549/125000000000000000:ℚ) (1440375629728,1444358025358)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (43852274483/34263296000:ℚ) (17166704783724,17209116256842), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17381062223890,17424990629234)⟩,⟨powerIntervalFromScaled (11841108143685177/1000000000000000000:ℚ) (15619345290,15763824690), powerIntervalFromScaled (8471155096625347/125000000000000000:ℚ) (198270253083,199381018979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16388187064896,16425193926454), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029)⟩,⟨powerIntervalFromScaled (85573738064185177/1000000000000000000:ℚ) (278499712739,279924384691), powerIntervalFromScaled (18202626581975347/125000000000000000:ℚ) (604135797909,606556611393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35142101047/25697472000:ℚ) (19847359416560,19909580417876), powerIntervalFromScaled (1179165737/856582400:ℚ) (20136523491383,20200985184786)⟩,⟨powerIntervalFromScaled (25037027813824653/125000000000000000:ℚ) (961173685449,964386862510), powerIntervalFromScaled (265758347411514823/1000000000000000000:ℚ) (1451094016297,1455090674764)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17381062223890,17424990629234), powerIntervalFromScaled (133051972331/102789888000:ℚ) (17596865861337,17642333713558)⟩,⟨powerIntervalFromScaled (18587094388195899/1000000000000000000:ℚ) (30122923771,30373123841), powerIntervalFromScaled (9430234674268477/125000000000000000:ℚ) (231796446538,233043151823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16911782505407,16952406018717)⟩,⟨powerIntervalFromScaled (87579863872295899/1000000000000000000:ℚ) (288060585613,289520241329), powerIntervalFromScaled (18582683327180977/125000000000000000:ℚ) (622596709111,625064687338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20136523491383,20200985184786), powerIntervalFromScaled (35607843173/25697472000:ℚ) (20427961690339,20494701032153)⟩,⟨powerIntervalFromScaled (25013031169394023/125000000000000000:ℚ) (959832091396,963042700245), powerIntervalFromScaled (266649637471304101/1000000000000000000:ℚ) (1458188266120,1462194302646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (133051972331/102789888000:ℚ) (17596865861337,17642333713558), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17814117245138,17861147165849)⟩,⟨powerIntervalFromScaled (25877857917868419/1000000000000000000:ℚ) (48779580493,49150971654), powerIntervalFromScaled (83657093818158589/1000000000000000000:ℚ) (269460373518,270851538515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16911782505407,16952406018717), powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867)⟩,⟨powerIntervalFromScaled (90050350016068419/1000000000000000000:ℚ) (299972526306,301475135131), powerIntervalFromScaled (152165429411158589/1000000000000000000:ℚ) (644086660297,646608558478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35607843173/25697472000:ℚ) (20427961690339,20494701032153), powerIntervalFromScaled (527069327/377904000:ℚ) (20721676850268,20790730994751)⟩,⟨powerIntervalFromScaled (199452489082041411/1000000000000000000:ℚ) (955281685446,958483563499), powerIntervalFromScaled (267080524972331581/1000000000000000000:ℚ) (1461621814854,1465632372572)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17814117245138,17861147165849), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18252969412989,18303191761407)⟩,⟨powerIntervalFromScaled (5770033363479471/500000000000000000:ℚ) (15044298311,15184270086), powerIntervalFromScaled (123594835863704049/1000000000000000000:ℚ) (475760740443,477829765871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697)⟩,⟨powerIntervalFromScaled (32915060098979471/500000000000000000:ℚ) (190060787279,191137078077), powerIntervalFromScaled (187312697477504049/1000000000000000000:ℚ) (871778452637,874814461416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20721676850268,20790730994751), powerIntervalFromScaled (18153228181/12848736000:ℚ) (21315949325642,21389745325739)⟩,⟨powerIntervalFromScaled (167161124649295951/1000000000000000000:ℚ) (738588493592,741335775891), powerIntervalFromScaled (148557644853120529/500000000000000000:ℚ) (1707070612879,1711376076220)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18252969412989,18303191761407), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969)⟩,⟨powerIntervalFromScaled (7143319146249781/250000000000000000:ℚ) (56353250274,56770628465), powerIntervalFromScaled (144151277338709063/1000000000000000000:ℚ) (595274599167,597672488909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576)⟩,⟨powerIntervalFromScaled (18164333856074781/250000000000000000:ℚ) (219439979028,220637447453), powerIntervalFromScaled (198049937661109063/1000000000000000000:ℚ) (945512493383,948695522709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (21315949325642,21389745325739), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21919363315605,21998052142518)⟩,⟨powerIntervalFromScaled (162146713926590937/1000000000000000000:ℚ) (706538152177,709211049576), powerIntervalFromScaled (74029546492475219/250000000000000000:ℚ) (1698732259231,1703028574365)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969), powerIntervalFromScaled (23047498903/17131648000:ℚ) (19148114091949,19204997418275)⟩,⟨powerIntervalFromScaled (47825215458038327/1000000000000000000:ℚ) (119332999955,120088382911), powerIntervalFromScaled (16692482756208451/100000000000000000:ℚ) (737068184236,739811983656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642)⟩,⟨powerIntervalFromScaled (81378485421338327/1000000000000000000:ℚ) (258836431095,260187659730), powerIntervalFromScaled (21068563858398451/100000000000000000:ℚ) (1034647556597,1037997400752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21919363315605,21998052142518), powerIntervalFromScaled (18618970307/12848736000:ℚ) (22531940986711,22615675165151)⟩,⟨powerIntervalFromScaled (15524840593791549/100000000000000000:ℚ) (663182647260,665751598118), powerIntervalFromScaled (293242559229561673/1000000000000000000:ℚ) (1674756450204,1679026134606)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (19148114091949,19204997418275), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19604430783933,19664784338005)⟩,⟨powerIntervalFromScaled (69315113887234057/1000000000000000000:ℚ) (204892296953,206030516251), powerIntervalFromScaled (191932993164041889/1000000000000000000:ℚ) (903276481743,906376342942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140)⟩,⟨powerIntervalFromScaled (92011578973734057/1000000000000000000:ℚ) (309536022351,311072625133), powerIntervalFromScaled (225236148612441889/1000000000000000000:ℚ) (1140352313838,1143885829913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18618970307/12848736000:ℚ) (22531940986711,22615675165151), powerIntervalFromScaled (1885184137/1284873600:ℚ) (23153704279245,23242637874553)⟩,⟨powerIntervalFromScaled (146449696312158111/1000000000000000000:ℚ) (609150084750,611583787655), powerIntervalFromScaled (288470239767565943/1000000000000000000:ℚ) (1635203465462,1639428143499)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19604430783933,19664784338005), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (147468460803462769/500000000000000000:ℚ) (1688870429137,1693155849240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (11473430464855897/250000000000000000:ℚ) (112378108320,113099143308), powerIntervalFromScaled (158730736276962769/500000000000000000:ℚ) (1879977633075,1884460104389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (23153704279245,23242637874553), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24424874388811,24524675113534)⟩,⟨powerIntervalFromScaled (29995213962137231/500000000000000000:ℚ) (166007808678,166980081579), powerIntervalFromScaled (86588693093044103/250000000000000000:ℚ) (2134306922257,2139009038815)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T33Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T33Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T33Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T33Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T33Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T33Pack4Fast.wy smallRowParametersB9T33Pack4Fast.wz smallRowParametersB9T33Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T34Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9260103273129/8000000000000:ℚ),(5836351273129/8000000000000:ℚ),(-123913/250000:ℚ)⟩

private def firstL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563)⟩,⟨powerIntervalFromScaled (798051002737231/500000000000000000:ℚ) (843178228,854524606), powerIntervalFromScaled (1063129023650696209/1000000000000000000:ℚ) (10931267159789,10932656151261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1063129023650696209/1000000000000000000:ℚ) (10931267159789,10932656151261)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (15961020057,16435162563), powerIntervalFromScaled (477677323/3212184000:ℚ) (151055054356,153961424053)⟩,⟨powerIntervalFromScaled (216289745281691113/250000000000000000:ℚ) (8097903489123,8100338301963), powerIntervalFromScaled (1075919190791215623/1000000000000000000:ℚ) (11123077192888,11124766684303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490)⟩,⟨powerIntervalFromScaled (190493850120766113/250000000000000000:ℚ) (6730273439751,6734071863461), powerIntervalFromScaled (1052534409410615623/1000000000000000000:ℚ) (10773174959806,10774319888028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (45088333,47683037), powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595)⟩,⟨powerIntervalFromScaled (209693683443141113/250000000000000000:ℚ) (7740699323029,7743524488448), powerIntervalFromScaled (1074271165701615623/1000000000000000000:ℚ) (11098303818959,11099954231484)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (151055054356,153961424053), powerIntervalFromScaled (1605006583/6424368000:ℚ) (472957478721,479562961121)⟩,⟨powerIntervalFromScaled (512786871112823787/500000000000000000:ℚ) (10374133787504,10374677533072), powerIntervalFromScaled (137619940848007871/125000000000000000:ℚ) (11501601936406,11503898239059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1174308403653,1185797230490), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318)⟩,⟨powerIntervalFromScaled (437086951202973787/500000000000000000:ℚ) (8221104763156,8223399688798), powerIntervalFromScaled (124829273981795371/125000000000000000:ℚ) (9980111556918,9980139867951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (411789774240,417803897595), powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813)⟩,⟨powerIntervalFromScaled (486583062078223787/500000000000000000:ℚ) (9611538523682,9612081167555), powerIntervalFromScaled (134360756849457871/125000000000000000:ℚ) (11107544910329,11109209891030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (472957478721,479562961121), powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826)⟩,⟨powerIntervalFromScaled (507436316076217907/500000000000000000:ℚ) (10217058452666,10217371524403), powerIntervalFromScaled (540197126064062769/500000000000000000:ℚ) (11190434019683,11192230161650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1978935179049,1993561359318), powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318)⟩,⟨powerIntervalFromScaled (406265706901617907/500000000000000000:ℚ) (7390456822385,7393641950285), powerIntervalFromScaled (464898241047662769/500000000000000000:ℚ) (8994005508678,8995364410920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (993158545932,1003639141813), powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820)⟩,⟨powerIntervalFromScaled (464232726226517907/500000000000000000:ℚ) (8975257396457,8976640156583), powerIntervalFromScaled (514187072703512769/500000000000000000:ℚ) (10415362721936,10415967579708)⟩⟩])))

private theorem firstLChecked : firstL.check smallRowParametersB9T34Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (998966219360,1009481347826), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1743683999342,1757582242296)⟩,⟨powerIntervalFromScaled (1189914719713/1250000000000:ℚ) (9307580343966,9308532051387), powerIntervalFromScaled (519831305564482093/500000000000000000:ℚ) (10582074174249,10582928511317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3016415861413,3032893531318), powerIntervalFromScaled (51477517/75580800:ℚ) (4295892782762,4312423188224)⟩,⟨powerIntervalFromScaled (13602493773/19531250000:ℚ) (5904023592947,5908458331468), powerIntervalFromScaled (418958823461832093/500000000000000000:ℚ) (7729180584803,7732017953085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1859280253836,1873553144820), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3027054723468,3043541802030)⟩,⟨powerIntervalFromScaled (823335819797/1000000000000:ℚ) (7534036148905,7537076508393), powerIntervalFromScaled (476815603840682093/500000000000000000:ℚ) (9331793880641,9332713513561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1743683999342,1757582242296), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2718575002752,2734717659259)⟩,⟨powerIntervalFromScaled (108230400231804629/125000000000000000:ℚ) (8107233837709,8109658149397), powerIntervalFromScaled (503740780864026213/500000000000000000:ℚ) (10109007502307,10109163895482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4295892782762,4312423188224), powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622)⟩,⟨powerIntervalFromScaled (69419055277267129/125000000000000000:ℚ) (4245544358852,4250730227600), powerIntervalFromScaled (376130341693026213/500000000000000000:ℚ) (6605650053818,6609554166820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3027054723468,3043541802030), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919)⟩,⟨powerIntervalFromScaled (85831921261054629/125000000000000000:ℚ) (5783494637657,5788008949941), powerIntervalFromScaled (439572244657726213/500000000000000000:ℚ) (8289283575987,8291499956905)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2718575002752,2734717659259), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3933176161566,3949894298106)⟩,⟨powerIntervalFromScaled (786114895654484377/1000000000000000000:ℚ) (7043082077940,7046600877045), powerIntervalFromScaled (987451384180221379/1000000000000000000:ℚ) (9817739099973,9817996427037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5825299284913,5839625255622), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7611670101752,7621117977136)⟩,⟨powerIntervalFromScaled (418992527751484377/1000000000000000000:ℚ) (2816422005904,2821511721120), powerIntervalFromScaled (676778955964121379/1000000000000000000:ℚ) (5662722956115,5667313414456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4510242723567,4526595976919), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6320541071497,6333735458714)⟩,⟨powerIntervalFromScaled (547730779593684377/1000000000000000000:ℚ) (4160939628122,4166141645605), powerIntervalFromScaled (808284612098721379/1000000000000000000:ℚ) (7334258851912,7337499566181)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3933176161566,3949894298106), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5395704526147,5410857819675)⟩,⟨powerIntervalFromScaled (89617307044722429/125000000000000000:ℚ) (6158739936978,6162995069192), powerIntervalFromScaled (245376815077833887/250000000000000000:ℚ) (9731772006045,9732149041108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7611670101752,7621117977136), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (36467330921959929/125000000000000000:ℚ) (1662260067423,1666515678007), powerIntervalFromScaled (153414466573183887/250000000000000000:ℚ) (4910084908879,4915063939542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6320541071497,6333735458714), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449)⟩,⟨powerIntervalFromScaled (51320834547547429/125000000000000000:ℚ) (2734302580403,2739359393612), powerIntervalFromScaled (185692692329558887/250000000000000000:ℚ) (6484617968970,6488621521893)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5395704526147,5410857819675), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6222237993702,6235671449788)⟩,⟨powerIntervalFromScaled (749550646201903791/1000000000000000000:ℚ) (6571015353748,6574948247640), powerIntervalFromScaled (907978170132305197/1000000000000000000:ℚ) (8688238967293,8689979944211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10783029654558,10786742239577)⟩,⟨powerIntervalFromScaled (294443567223003791/1000000000000000000:ℚ) (1684756973602,1689037825041), powerIntervalFromScaled (481414342239505197/1000000000000000000:ℚ) (3447867300923,3453102662212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8468173174874,8474575619449), powerIntervalFromScaled (25310114221/25697472000:ℚ) (9671373324532,9672842375909)⟩,⟨powerIntervalFromScaled (405833553589803791/1000000000000000000:ℚ) (2688508406356,2693545351317), powerIntervalFromScaled (600731305259605197/1000000000000000000:ℚ) (4760154233273,4765191787808)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6222237993702,6235671449788), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7113409722031,7124431212989)⟩,⟨powerIntervalFromScaled (183317608460264683/250000000000000000:ℚ) (6364158189210,6368257518267), powerIntervalFromScaled (454169045910070487/500000000000000000:ℚ) (8693256038157,8694990868056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10783029654558,10786742239577), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549)⟩,⟨powerIntervalFromScaled (61925974371264683/250000000000000000:ℚ) (1309754335182,1313553504099), powerIntervalFromScaled (226129462867270487/500000000000000000:ℚ) (3147963437919,3153152247390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/25697472000:ℚ) (9671373324532,9672842375909), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10957674720782,10962251631644)⟩,⟨powerIntervalFromScaled (87372097993889683/250000000000000000:ℚ) (2162492259902,2167215957705), powerIntervalFromScaled (281712279368570487/500000000000000000:ℚ) (4335729243895,4340895255038)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7113409722031,7124431212989), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8070011452052,8077880987045)⟩,⟨powerIntervalFromScaled (360442361400652573/500000000000000000:ℚ) (6208181006098,6212399518189), powerIntervalFromScaled (912732082968517303/1000000000000000000:ℚ) (8754578510104,8756237874176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11970262692336,11980096576549), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13225165666976,13242057337152)⟩,⟨powerIntervalFromScaled (102233543895302573/500000000000000000:ℚ) (990466020563,993734611854), powerIntervalFromScaled (427046785938017303/1000000000000000000:ℚ) (2895628149007,2900746363836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10957674720782,10962251631644), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12330014818630,12341812875937)⟩,⟨powerIntervalFromScaled (147245766956052573/500000000000000000:ℚ) (1685156768875,1689438064980), powerIntervalFromScaled (528305583093417303/1000000000000000000:ℚ) (3947741999639,3952973725636)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8070011452052,8077880987045), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9092798339282,9096729856262)⟩,⟨powerIntervalFromScaled (712543634894630427/1000000000000000000:ℚ) (6103825203677,6108120347611), powerIntervalFromScaled (230318261408409229/250000000000000000:ℚ) (8874161829655,8875672275332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13225165666976,13242057337152), powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227)⟩,⟨powerIntervalFromScaled (164891401898130427/1000000000000000000:ℚ) (724026028945,726739765091), powerIntervalFromScaled (101439406035309229/250000000000000000:ℚ) (2687775747659,2692812365761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12330014818630,12341812875937), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498)⟩,⟨powerIntervalFromScaled (241114796471030427/1000000000000000000:ℚ) (1259314784359,1263038320682), powerIntervalFromScaled (123818177243959229/250000000000000000:ℚ) (3593386567539,3598630908290)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9092798339282,9096729856262), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10181655552215,10182492552776)⟩,⟨powerIntervalFromScaled (88537455672378451/125000000000000000:ℚ) (6050941741454,6055274752233), powerIntervalFromScaled (934063846023658589/1000000000000000000:ℚ) (9054195732608,9055477664545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14548326588706,14573252186227), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680)⟩,⟨powerIntervalFromScaled (16140027423578451/125000000000000000:ℚ) (507055571489,509214468548), powerIntervalFromScaled (388511021081258589/1000000000000000000:ℚ) (2522994392267,2527950112307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13790763454263,13811018240498), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15340783887672,15370789351808)⟩,⟨powerIntervalFromScaled (23683745684478451/125000000000000000:ℚ) (886441615813,889507548228), powerIntervalFromScaled (464267334525558589/1000000000000000000:ℚ) (3270449564756,3275662096918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10181655552215,10182492552776), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11333307393265,11339786351491)⟩,⟨powerIntervalFromScaled (353940303859279471/500000000000000000:ℚ) (6045728031093,6050064739568), powerIntervalFromScaled (951282663416109063/1000000000000000000:ℚ) (9298336985678,9299300913702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15940312627383,15974286812680), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880)⟩,⟨powerIntervalFromScaled (48642291989829471/500000000000000000:ℚ) (335709532038,337337046254), powerIntervalFromScaled (375416955899309063/1000000000000000000:ℚ) (2400092534587,2404977977091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15340783887672,15370789351808), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578)⟩,⟨powerIntervalFromScaled (69829033154929471/500000000000000000:ℚ) (568440763170,570768073061), powerIntervalFromScaled (435369829870409063/1000000000000000000:ℚ) (2978197248483,2983341886123)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11333307393265,11339786351491), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11934351391287,11943991907714)⟩,⟨powerIntervalFromScaled (773925766514138327/1000000000000000000:ℚ) (6884573982355,6888237002839), powerIntervalFromScaled (90335718629608451/100000000000000000:ℚ) (8623906237144,8625725669609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17401671694558,17445746588880), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18158532418758,18208063647387)⟩,⟨powerIntervalFromScaled (147518592546838327/1000000000000000000:ℚ) (615637027902,618087318334), powerIntervalFromScaled (29652075616678451/100000000000000000:ℚ) (1702097241554,1706397255501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16980905178378,17022011765578), powerIntervalFromScaled (22311859659/17131648000:ℚ) (17835004093096,17882184837668)⟩,⟨powerIntervalFromScaled (180106473518738327/1000000000000000000:ℚ) (823357364422,826292023706), powerIntervalFromScaled (33859740778478451/100000000000000000:ℚ) (2065034421165,2069681226279)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11934351391287,11943991907714), powerIntervalFromScaled (950273073/856582400:ℚ) (12552308816989,12565344736092)⟩,⟨powerIntervalFromScaled (779259074078534057/1000000000000000000:ℚ) (6953789404290,6957390079954), powerIntervalFromScaled (913309263230241889/1000000000000000000:ℚ) (8762643663913,8764293057113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18158532418758,18208063647387), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909)⟩,⟨powerIntervalFromScaled (136973743396834057/1000000000000000000:ℚ) (552596071188,554880860929), powerIntervalFromScaled (290891160483141889/1000000000000000000:ℚ) (1655231023128,1659478658558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22311859659/17131648000:ℚ) (17835004093096,17882184837668), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18711925073639,18765537996786)⟩,⟨powerIntervalFromScaled (159239748009134057/1000000000000000000:ℚ) (688163172919,690792493544), powerIntervalFromScaled (323243993049341889/1000000000000000000:ℚ) (1930064266848,1934593678559)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12552308816989,12565344736092), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13187253916700,13203924080282)⟩,⟨powerIntervalFromScaled (196430082738255897/250000000000000000:ℚ) (7037933447174,7041457011275), powerIntervalFromScaled (231101243046916729/250000000000000000:ℚ) (8918139666025,8919594767211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18932933846513,18988198042909), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333)⟩,⟨powerIntervalFromScaled (31872738186980897/250000000000000000:ℚ) (497762822559,499895329015), powerIntervalFromScaled (71585617308816729/250000000000000000:ℚ) (1617664289756,1621868575540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18711925073639,18765537996786), powerIntervalFromScaled (69902006347/51394944000:ℚ) (19611763360176,19672173079545)⟩,⟨powerIntervalFromScaled (34723857756680897/250000000000000000:ℚ) (563924904695,566240161089), powerIntervalFromScaled (77110836630666729/250000000000000000:ℚ) (1802694639794,1807100929904)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13187253916700,13203924080282), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (793321152584524823/1000000000000000000:ℚ) (7137322998827,7140753636438), powerIntervalFromScaled (468327304165112769/500000000000000000:ℚ) (9090799201680,9092034047006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19724939650061,19786217862333), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (119082910660324823/1000000000000000000:ℚ) (450674395377,452669262267), powerIntervalFromScaled (141443017497062769/500000000000000000:ℚ) (1589299711846,1593470443597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69902006347/51394944000:ℚ) (19611763360176,19672173079545), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (119082910660324823/1000000000000000000:ℚ) (450674395377,452669262267), powerIntervalFromScaled (147101831991312769/500000000000000000:ℚ) (1682757861872,1687036487801)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T34Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T34Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T34Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (702802137841596209/1000000000000000000:ℚ) (5982653333192,5987034266992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (843204942349696209/1000000000000000000:ℚ) (7800324336896,7803085946820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1794600709777,1808668148314), powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (702802137841596209/1000000000000000000:ℚ) (5982653333192,5987034266992)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823)⟩,⟨powerIntervalFromScaled (113612059412441113/250000000000000000:ℚ) (3170185074738,3175378684798), powerIntervalFromScaled (78880159704752571/125000000000000000:ℚ) (5113990836373,5118879845925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469)⟩,⟨powerIntervalFromScaled (140977144471291113/250000000000000000:ℚ) (4341155754422,4346320484916), powerIntervalFromScaled (95138467036052571/125000000000000000:ℚ) (6719113109206,6722921132493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918)⟩,⟨powerIntervalFromScaled (87404128885066113/250000000000000000:ℚ) (2163647131589,2168371702446), powerIntervalFromScaled (69279409821740071/125000000000000000:ℚ) (4233109854480,4238298248360)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4552768157889,4569080694266)⟩,⟨powerIntervalFromScaled (539163046117978621/1000000000000000000:ℚ) (4066472963649,4071690113758), powerIntervalFromScaled (61597073350933903/100000000000000000:ℚ) (4937064369311,4942032170675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3149881922723,3166465456469), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099)⟩,⟨powerIntervalFromScaled (635372700734678621/1000000000000000000:ℚ) (5165201283087,5170065846299), powerIntervalFromScaled (72543285244433903/100000000000000000:ℚ) (6265316023280,6269491518474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5294059297371,5309386079918), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984)⟩,⟨powerIntervalFromScaled (418921014546178621/1000000000000000000:ℚ) (2815721829713,2820811278966), powerIntervalFromScaled (51101511497953903/100000000000000000:ℚ) (3760957885070,3766202181549)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4552768157889,4569080694266), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4711330351810,4727475300992)⟩,⟨powerIntervalFromScaled (141663129676744511/250000000000000000:ℚ) (4371959232827,4377116510987), powerIntervalFromScaled (150799821986015939/250000000000000000:ℚ) (4788666798864,4793693735398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3590228261302,3606984148099), powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827)⟩,⟨powerIntervalFromScaled (163875631480869511/250000000000000000:ℚ) (5405282216121,5410022645228), powerIntervalFromScaled (174863319400690939/250000000000000000:ℚ) (5941174052206,5945583554050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5757033682884,5771501009984), powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085)⟩,⟨powerIntervalFromScaled (109589143899419511/250000000000000000:ℚ) (3008004284649,3013157654430), powerIntervalFromScaled (120693183861140939/250000000000000000:ℚ) (3462047526316,3467284141665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4711330351810,4727475300992), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (35544487205049301/62500000000000000:ℚ) (4395121468578,4400272939296), powerIntervalFromScaled (603142639353915623/1000000000000000000:ℚ) (4788011740251,4793038923447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3822229407875,3838975228827), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268)⟩,⟨powerIntervalFromScaled (40606754955936801/62500000000000000:ℚ) (5335823979847,5340601914186), powerIntervalFromScaled (692052733747415623/1000000000000000000:ℚ) (5849831870128,5854302824120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (5996479085652,6010434732085), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796)⟩,⟨powerIntervalFromScaled (27008007208886801/62500000000000000:ℚ) (2945951196810,2951085908825), powerIntervalFromScaled (474627765969715623/1000000000000000000:ℚ) (3377296478923,3382524356306)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5037360160777,5053085257016)⟩,⟨powerIntervalFromScaled (284110756318073787/500000000000000000:ℚ) (4389603410934,4394756281001), powerIntervalFromScaled (150146641527235907/250000000000000000:ℚ) (4758483721824,4763521890923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130)⟩,⟨powerIntervalFromScaled (320433350112373787/500000000000000000:ℚ) (5230386494011,5235218894637), powerIntervalFromScaled (170413681948660907/250000000000000000:ℚ) (5722245466395,5726798849623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530)⟩,⟨powerIntervalFromScaled (211557650442373787/500000000000000000:ℚ) (2856879621376,2861984285057), powerIntervalFromScaled (115936682424585907/250000000000000000:ℚ) (3265109053141,3270320689094)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (353090258388,358497602088), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5037360160777,5053085257016), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5204845869815,5220317630446)⟩,⟨powerIntervalFromScaled (70653852608192291/125000000000000000:ℚ) (4355990730117,4361151910294), powerIntervalFromScaled (595588347774673797/1000000000000000000:ℚ) (4700909570035,4705968407557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4310113249942,4326633381130), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443)⟩,⟨powerIntervalFromScaled (78628040220729791/125000000000000000:ℚ) (5090199002254,5095099121279), powerIntervalFromScaled (668313038858173797/1000000000000000000:ℚ) (5559837470533,5564489907266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6491384903660,6504147374530), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023)⟩,⟨powerIntervalFromScaled (51420791075979791/125000000000000000:ℚ) (2742063328804,2747123400240), powerIntervalFromScaled (450185873486373797/1000000000000000000:ℚ) (3126967067152,3132151135343)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5204845869815,5220317630446), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5375323997390,5390512778314)⟩,⟨powerIntervalFromScaled (69974281922723919/125000000000000000:ℚ) (4295096535663,4300271827775), powerIntervalFromScaled (588212403473539909/1000000000000000000:ℚ) (4616349091199,4621436460424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4566083205470,4582382621443), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4830128480700,4846131945817)⟩,⟨powerIntervalFromScaled (76779042328936419/125000000000000000:ℚ) (4916781768319,4921758031293), powerIntervalFromScaled (652088669908039909/1000000000000000000:ℚ) (5364326117229,5369088816158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6746883899003,6758962553023), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7007772217189,7019107375754)⟩,⟨powerIntervalFromScaled (49616849454723919/125000000000000000:ℚ) (2603070413649,2608067302933), powerIntervalFromScaled (434008600554739909/1000000000000000000:ℚ) (2964643398084,2969783924666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (168424030939,171579681366), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5375323997390,5390512778314), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5548803324058,5563678958911)⟩,⟨powerIntervalFromScaled (275986617510468773/500000000000000000:ℚ) (4207967396672,4213160737208), powerIntervalFromScaled (72316579060082871/125000000000000000:ℚ) (4506109796311,4511231042006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4830128480700,4846131945817), powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589)⟩,⟨powerIntervalFromScaled (298274550776568773/500000000000000000:ℚ) (4711959365638,4717014313925), powerIntervalFromScaled (79131523018707871/125000000000000000:ℚ) (5137745905464,5142623665432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7007772217189,7019107375754), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957)⟩,⟨powerIntervalFromScaled (189940598708168773/500000000000000000:ℚ) (2441777871471,2446688133605), powerIntervalFromScaled (51910976312595371/125000000000000000:ℚ) (2780221547255,2785297185035)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5548803324058,5563678958911), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5904800191644,5918956970364)⟩,⟨powerIntervalFromScaled (261962534949317907/500000000000000000:ℚ) (3900152520160,3905388668558), powerIntervalFromScaled (114055927406384219/200000000000000000:ℚ) (4412781869903,4417928795764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5102290455125,5117920293589), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5671125920345,5685765911661)⟩,⟨powerIntervalFromScaled (273622087884467907/500000000000000000:ℚ) (4155556208380,4160759170999), powerIntervalFromScaled (122986184785044219/200000000000000000:ℚ) (4924929317577,4929902195804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7274068478872,7284599334957), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7822958057975,7831693435919)⟩,⟨powerIntervalFromScaled (166325711671567907/500000000000000000:ℚ) (2012424978897,2017027568950), powerIntervalFromScaled (79550624310104219/200000000000000000:ℚ) (2610891082723,2615891802817)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (22435514745,23066262920), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5904800191644,5918956970364), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (12411681412436863/25000000000000000:ℚ) (3606017881249,3611262600357), powerIntervalFromScaled (268604990417912769/500000000000000000:ℚ) (4045034111029,4050254262715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5671125920345,5685765911661), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (12411681412436863/25000000000000000:ℚ) (3606017881249,3611262600357), powerIntervalFromScaled (280288703982862769/500000000000000000:ℚ) (4303851937932,4309025276320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7822958057975,7831693435919), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (7126270739659363/25000000000000000:ℚ) (1607046290122,1611238099047), powerIntervalFromScaled (172697097101362769/500000000000000000:ℚ) (2125690246340,2130385659576)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7045702410792,7056925768689)⟩,⟨powerIntervalFromScaled (4219974231311/10000000000000:ℚ) (2845891791642,2850992476759), powerIntervalFromScaled (256134379944582093/500000000000000000:ℚ) (3774404993505,3779648818877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7576495736965,7586059665840)⟩,⟨powerIntervalFromScaled (46135504177/125000000000:ℚ) (2341345788448,2346194496122), powerIntervalFromScaled (256134379944582093/500000000000000000:ℚ) (3774404993505,3779648818877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9601278887448,9603054798862)⟩,⟨powerIntervalFromScaled (836922600569/5000000000000:ℚ) (740026698051,742777271022), powerIntervalFromScaled (150094782726332093/500000000000000000:ℚ) (1732859862479,1737193253338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7045702410792,7056925768689), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321)⟩,⟨powerIntervalFromScaled (43960687131029629/125000000000000000:ℚ) (2182323112749,2187061680485), powerIntervalFromScaled (238639860291526213/500000000000000000:ℚ) (3404818594018,3410049637641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7576495736965,7586059665840), powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101)⟩,⟨powerIntervalFromScaled (29669163308779629/125000000000000000:ℚ) (1230800472052,1234479983559), powerIntervalFromScaled (212100193982876213/500000000000000000:ℚ) (2867557831470,2872666303886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9601278887448,9603054798862), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265)⟩,⟨powerIntervalFromScaled (6190658356729629/125000000000000000:ℚ) (125561743547,126347394338), powerIntervalFromScaled (110861036458726213/500000000000000000:ℚ) (1114529445222,1118019434813)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7867713594080,7876294707321), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8297330124266,8304372690758)⟩,⟨powerIntervalFromScaled (350667056389284377/1000000000000000000:ℚ) (2173123712678,2177855414447), powerIntervalFromScaled (107302147946455489/250000000000000000:ℚ) (2917004411740,2922129785307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9015367963466,9019616613101), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9786213856793,9787175196994)⟩,⟨powerIntervalFromScaled (202386805765684377/1000000000000000000:ℚ) (975821569370,979062613711), powerIntervalFromScaled (78610788711805489/250000000000000000:ℚ) (1853998312147,1858455689584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11572200301940,11579918763736)⟩,⟨powerIntervalFromScaled (23112449091484377/1000000000000000000:ℚ) (41375539501,41700339351), powerIntervalFromScaled (31654025041380489/250000000000000000:ℚ) (492795266795,494913564430)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8297330124266,8304372690758), powerIntervalFromScaled (355453673/377904000:ℚ) (8739434633185,8744788762882)⟩,⟨powerIntervalFromScaled (34048007899516097/100000000000000000:ℚ) (2081780577045,2086441052897), powerIntervalFromScaled (429575872028821379/1000000000000000000:ℚ) (2920641029375,2925767598547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9786213856793,9787175196994), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019)⟩,⟨powerIntervalFromScaled (15579109088146097/100000000000000000:ℚ) (666562101652,669139297060), powerIntervalFromScaled (280687498776121379/1000000000000000000:ℚ) (1571339886521,1575488999993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11572200301940,11579918763736), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102088854261421379/1000000000000000000:ℚ) (360128107825,361837800014)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8739434633185,8744788762882), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9194086198362,9197598367208)⟩,⟨powerIntervalFromScaled (42283050200559929/125000000000000000:ℚ) (2062076783399,2066721153965), powerIntervalFromScaled (87643810857461381/200000000000000000:ℚ) (3006629811103,3011782787515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10588911517083,10591678644019), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929)⟩,⟨powerIntervalFromScaled (14352877441547429/125000000000000000:ℚ) (427384182097,429308415076), powerIntervalFromScaled (50654273179501381/200000000000000000:ℚ) (1352854139862,1356715734838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12273098683804,12284582744899), powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16970529845081381/200000000000000000:ℚ) (275087925188,276500000399)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9194086198362,9197598367208), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9426135288879,9428667785105)⟩,⟨powerIntervalFromScaled (91944257596812313/250000000000000000:ℚ) (2329278436754,2334119340125), powerIntervalFromScaled (422842552810781279/1000000000000000000:ℚ) (2854197505466,2859301203551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11425059876491,11432012187929), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11856109971586,11865330909569)⟩,⟨powerIntervalFromScaled (31027679485212313/250000000000000000:ℚ) (478656074252,480733535045), powerIntervalFromScaled (199745184997881279/1000000000000000000:ℚ) (957324366999,960530168134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12996447913307,13012010885669), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42606381316281279/1000000000000000000:ℚ) (100847233225,101509942470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9426135288879,9428667785105), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496)⟩,⟨powerIntervalFromScaled (7486920513814753/20000000000000000:ℚ) (2390126124565,2395005480790), powerIntervalFromScaled (108052836895008887/250000000000000000:ℚ) (2946777748963,2951912721657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11856109971586,11865330909569), powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748)⟩,⟨powerIntervalFromScaled (2197717559310753/20000000000000000:ℚ) (400881303036,402722945361), powerIntervalFromScaled (47303469827333887/250000000000000000:ℚ) (884696965556,887759355867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13366576634680,13384298917176), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9541803249983887/250000000000000000:ℚ) (85913322840,86497646076)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9661342805075,9662855909496), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9899715831733,9900169385912)⟩,⟨powerIntervalFromScaled (383100852589503791/1000000000000000000:ℚ) (2471981043866,2476908654188), powerIntervalFromScaled (221890013004602169/500000000000000000:ℚ) (3062366289565,3067534503863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12295847966971,12307457386748), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12744301357188,12758420962783)⟩,⟨powerIntervalFromScaled (97275694902403791/1000000000000000000:ℚ) (335664851969,337292213546), powerIntervalFromScaled (90164754909802169/500000000000000000:ℚ) (824842971352,827780799415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (41491844625196209/1000000000000000000:ℚ) (97027647609,97670630152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9899715831733,9900169385912), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10140614800179,10141261390772)⟩,⟨powerIntervalFromScaled (394008668832157473/1000000000000000000:ℚ) (2575165934837,2580148881940), powerIntervalFromScaled (457577039573705197/1000000000000000000:ℚ) (3202027497716,3207227600179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12744301357188,12758420962783), powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341)⟩,⟨powerIntervalFromScaled (86309748275257473/1000000000000000000:ℚ) (281995663527,283433180961), powerIntervalFromScaled (173118487028205197/1000000000000000000:ℚ) (777239865546,780074217723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14123811090721,14146096358059), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45428662560542527/1000000000000000000:ℚ) (110723193854,111435966354)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10140614800179,10141261390772), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10384198679617,10385986442478)⟩,⟨powerIntervalFromScaled (101778727723039683/250000000000000000:ℚ) (2700881919854,2705924342034), powerIntervalFromScaled (473694145821786197/1000000000000000000:ℚ) (3367624002612,3372850691469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13201497271882,13218250596341), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13667462486456,13686974872594)⟩,⟨powerIntervalFromScaled (19254016970139683/250000000000000000:ℚ) (238875162376,240149646338), powerIntervalFromScaled (167605898651486197/1000000000000000000:ℚ) (741452782574,744206614544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14510943923450,14535634704699), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11845407569410317/250000000000000000:ℚ) (117724188963,118471679397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10384198679617,10385986442478), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10630927494169,10633897886727)⟩,⟨powerIntervalFromScaled (16899748401852661/40000000000000000:ℚ) (2850768250293,2855870708569), powerIntervalFromScaled (246071011614320487/500000000000000000:ℚ) (3560348270938,3565591322325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13667462486456,13686974872594), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894)⟩,⟨powerIntervalFromScaled (2776851893184661/40000000000000000:ℚ) (205349651376,206489755335), powerIntervalFromScaled (81907821272370487/500000000000000000:ℚ) (717155823361,719853588553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14903771664324,14930951854176), powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1892907733895339/40000000000000000:ℚ) (117510950076,118257392046)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10630927494169,10633897886727), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10880807657527,10885002564138)⟩,⟨powerIntervalFromScaled (220086282546002573/500000000000000000:ℚ) (3026172869052,3031331354643), powerIntervalFromScaled (256450067009738719/500000000000000000:ℚ) (3781183064935,3786426626953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14142223432236,14164622013894), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970)⟩,⟨powerIntervalFromScaled (31775416254402573/500000000000000000:ℚ) (180551567949,181587289469), powerIntervalFromScaled (80885270106388719/500000000000000000:ℚ) (704151812355,706819089430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15302307526346,15332061920664), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15706564593399,15738978882107)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22881065400888719/500000000000000000:ℚ) (111909060806,112627757548)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10880807657527,10885002564138), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11133845528216,11139307257210)⟩,⟨powerIntervalFromScaled (46017781694021673/100000000000000000:ℚ) (3228571915636,3233777085179), powerIntervalFromScaled (535992289418917303/1000000000000000000:ℚ) (4031685470865,4036907409723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14625806206204,14651219889970), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688)⟩,⟨powerIntervalFromScaled (5942893989241673/100000000000000000:ℚ) (163749397529,164711658176), powerIntervalFromScaled (161492434551217303/1000000000000000000:ℚ) (702389216607,705052334991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15706564593399,15738978882107), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (53416595831717303/1000000000000000000:ℚ) (140186579522,141041595119)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11133845528216,11139307257210), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11390047410634,11396818691419)⟩,⟨powerIntervalFromScaled (482534751378930427/1000000000000000000:ℚ) (3459561899918,3464798301437), powerIntervalFromScaled (2807206899245481/5000000000000000:ℚ) (4313517356294,4318688508428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15118236580299,15146796027688), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402)⟩,⟨powerIntervalFromScaled (57078858480630427/1000000000000000000:ℚ) (154403013341,155323357430), powerIntervalFromScaled (815011373203981/5000000000000000:ℚ) (711975000759,714660660131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16116555823036,16151716583140), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16532294049165,16570288737918)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (315851751835481/5000000000000000:ℚ) (178979156586,180008101644)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11390047410634,11396818691419), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11649419556080,11657543536291)⟩,⟨powerIntervalFromScaled (507267688346634571/1000000000000000000:ℚ) (3720851296210,3726096589952), powerIntervalFromScaled (147317362443859229/250000000000000000:ℚ) (4628437889579,4633521314131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15619540010332,15651377620402), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907)⟩,⟨powerIntervalFromScaled (56522888285034571/1000000000000000000:ℚ) (152217215545,153127641708), powerIntervalFromScaled (41580047451409229/250000000000000000:ℚ) (733182486465,735917363758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16532294049165,16570288737918), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18761196480584229/250000000000000000:ℚ) (230021404264,231261095703)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11649419556080,11657543536291), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11911968163738,11921488406432)⟩,⟨powerIntervalFromScaled (66800007501678451/125000000000000000:ℚ) (4014251934083,4019476112163), powerIntervalFromScaled (77437220442175347/125000000000000000:ℚ) (4978296068432,4983246303179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16129741644516,16164991536907), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029)⟩,⟨powerIntervalFromScaled (7222808456715951/125000000000000000:ℚ) (157183215629,158116110805), powerIntervalFromScaled (21433194336725347/125000000000000000:ℚ) (766453779942,769264116461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16953791984662,16994708932847), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17381062223890,17424990629234)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11132565084900347/125000000000000000:ℚ) (295181710052,296667126599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11911968163738,11921488406432), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12177699381637,12188659862542)⟩,⟨powerIntervalFromScaled (563954479489795899/1000000000000000000:ℚ) (4341670484058,4346835092575), powerIntervalFromScaled (652146863578058589/1000000000000000000:ℚ) (5365023449368,5369785772841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16648866331657,16687664330029), powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867)⟩,⟨powerIntervalFromScaled (60878241257295899/1000000000000000000:ℚ) (169598481392,170586582587), powerIntervalFromScaled (178457046786158589/1000000000000000000:ℚ) (812396920999,815308083063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17381062223890,17424990629234), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17814117245138,17861147165849)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105237457562858589/1000000000000000000:ℚ) (376420085605,378183279398)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12177699381637,12188659862542), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12446619307589,12459064412386)⟩,⟨powerIntervalFromScaled (297976400814529471/500000000000000000:ℚ) (4705100259534,4710157626394), powerIntervalFromScaled (687236622213804049/1000000000000000000:ℚ) (5790627216009,5795136918178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17176938629000,17219422244867), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697)⟩,⟨powerIntervalFromScaled (32915060098979471/500000000000000000:ℚ) (190060787279,191137078077), powerIntervalFromScaled (187312697477504049/1000000000000000000:ℚ) (871778452637,874814461416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17814117245138,17861147165849), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18252969412989,18303191761407)⟩,⟨powerIntervalFromScaled (5770033363479471/500000000000000000:ℚ) (15044298311,15184270086), powerIntervalFromScaled (123594835863704049/1000000000000000000:ℚ) (475760740443,477829765871)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12446619307589,12459064412386), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12718733990095,12732708511752)⟩,⟨powerIntervalFromScaled (157604044276674781/250000000000000000:ℚ) (5106613486776,5111505958040), powerIntervalFromScaled (724786287878709063/1000000000000000000:ℚ) (6257183677559,6261365341028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17713982809765,17760291226697), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576)⟩,⟨powerIntervalFromScaled (18164333856074781/250000000000000000:ℚ) (219439979028,220637447453), powerIntervalFromScaled (198049937661109063/1000000000000000000:ℚ) (945512493383,948695522709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18252969412989,18303191761407), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969)⟩,⟨powerIntervalFromScaled (7143319146249781/250000000000000000:ℚ) (56353250274,56770628465), powerIntervalFromScaled (144151277338709063/1000000000000000000:ℚ) (595274599167,597672488909)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12718733990095,12732708511752), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12994049429224,13009598565372)⟩,⟨powerIntervalFromScaled (667365100748338327/1000000000000000000:ℚ) (5548354136073,5553013323106), powerIntervalFromScaled (76481452661308451/100000000000000000:ℚ) (6766832250188,6770599043490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18260022870386,18310296928576), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642)⟩,⟨powerIntervalFromScaled (81378485421338327/1000000000000000000:ℚ) (258836431095,260187659730), powerIntervalFromScaled (21068563858398451/100000000000000000:ℚ) (1034647556597,1037997400752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18697630980605,18751137516969), powerIntervalFromScaled (23047498903/17131648000:ℚ) (19148114091949,19204997418275)⟩,⟨powerIntervalFromScaled (47825215458038327/1000000000000000000:ℚ) (119332999955,120088382911), powerIntervalFromScaled (16692482756208451/100000000000000000:ℚ) (737068184236,739811983656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12994049429224,13009598565372), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13272571577476,13289740927823)⟩,⟨powerIntervalFromScaled (706819454905434057/1000000000000000000:ℚ) (6032531360202,6036877399469), powerIntervalFromScaled (807339459436541889/1000000000000000000:ℚ) (7321769943836,7325022928014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18815082537465,18869464718642), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140)⟩,⟨powerIntervalFromScaled (92011578973734057/1000000000000000000:ℚ) (309536022351,311072625133), powerIntervalFromScaled (225236148612441889/1000000000000000000:ℚ) (1140352313838,1143885829913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (19148114091949,19204997418275), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19604430783933,19664784338005)⟩,⟨powerIntervalFromScaled (69315113887234057/1000000000000000000:ℚ) (204892296953,206030516251), powerIntervalFromScaled (191932993164041889/1000000000000000000:ℚ) (903276481743,906376342942)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13272571577476,13289740927823), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13554306340613,13573141904402)⟩,⟨powerIntervalFromScaled (187199637135255897/250000000000000000:ℚ) (6561413550891,6565354377775), powerIntervalFromScaled (213094674034741729/250000000000000000:ℚ) (7924246354281,7926873803628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19379185274463,19437819687140), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175)⟩,⟨powerIntervalFromScaled (26143518415930897/250000000000000000:ℚ) (372968745688,374720691206), powerIntervalFromScaled (60429331610066729/250000000000000000:ℚ) (1263901303999,1267631835129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19604430783933,19664784338005), powerIntervalFromScaled (4155155623/3023232000:ℚ) (20066592988509,20130511037965)⟩,⟨powerIntervalFromScaled (23265408796180897/250000000000000000:ℚ) (314694904453,316249668470), powerIntervalFromScaled (54798193873316729/250000000000000000:ℚ) (1096058285787,1099516618002)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13554306340613,13573141904402), powerIntervalFromScaled (232871063/200761500:ℚ) (13839259578472,13859807751976)⟩,⟨powerIntervalFromScaled (793321152584524823/1000000000000000000:ℚ) (7137322998827,7140753636438), powerIntervalFromScaled (449974682969462769/500000000000000000:ℚ) (8576559144306,8578435881839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19952354288126,20015386653175), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (119082910660324823/1000000000000000000:ℚ) (450674395377,452669262267), powerIntervalFromScaled (130072285593812769/500000000000000000:ℚ) (1406661324361,1410598110783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4155155623/3023232000:ℚ) (20066592988509,20130511037965), powerIntervalFromScaled (371798021/267682000:ℚ) (20534612534687,20602190171218)⟩,⟨powerIntervalFromScaled (119082910660324823/1000000000000000000:ℚ) (450674395377,452669262267), powerIntervalFromScaled (124360350574662769/500000000000000000:ℚ) (1317593092185,1321403763463)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T34Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T34Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T34Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T34Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T34Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T34Pack4Fast.wy smallRowParametersB9T34Pack4Fast.wz smallRowParametersB9T34Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7857030273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4905878273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-45763/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8081458273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3786586273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-75139/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8530536273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3206536273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-679/12500:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8649513273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5323497273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-341737/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9260103273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5836351273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-123913/250000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T30Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T31Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB9T32Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB9T33Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4.smallRow310TriangleB9T34Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
