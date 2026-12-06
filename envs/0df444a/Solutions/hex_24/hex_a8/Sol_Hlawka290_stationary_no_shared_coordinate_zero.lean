-- Prove2me | solution 1 for Hlawka290.stationary_no_shared_coordinate_zero
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T17:29:56.972767+00:00
-- url     : https://prove2.me/submissions/3ec3d92a-1316-43dd-8942-c87e24b6430e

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
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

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

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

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
open Set Filter HlawkaSchatten.DiagonalConstruction
open scoped BigOperators Topology

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem localReplay404_second_derivative_nonneg_at_minimum {f g : ℝ→ℝ} {D : ℝ}
    (minimized : ∀ t, f 0≤f t) (first : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t)
    (second : HasDerivAt g D 0) : 0≤D := by
  have hmin : IsLocalMin f 0 := Filter.Eventually.of_forall minimized
  have hgz : g 0=0 := (first.self_of_nhds.deriv).symm.trans hmin.deriv_eq_zero
  by_contra! neg
  have ev : {t : ℝ | slope g 0 t<0}∈𝓝[Ioi 0] (0:ℝ) :=
    (second.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)) (Iio_mem_nhds neg)
  obtain ⟨r,hr,near⟩ := Metric.mem_nhdsWithin_iff.mp ev
  obtain ⟨s,hs,derivative⟩ := Metric.mem_nhds_iff.mp first
  let b := min r s/2
  have hb : 0<b := half_pos (lt_min hr hs)
  have br : b<r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have bs : b<s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  have hd (t : ℝ) (ht₀ : 0≤t) (htb : t≤b) : HasDerivAt f (g t) t := by
    apply derivative
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht₀]
    exact htb.trans_lt bs
  obtain ⟨t,ht,eq⟩ := exists_deriv_eq_slope f hb
    (fun t ht => (hd t ht.1 ht.2).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1.le ht.2.le).differentiableAt.differentiableWithinAt)
  have t_ball : t∈Metric.ball 0 r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans br
  have slope_negative : slope g 0 t<0 := near ⟨t_ball,ht.1⟩
  rw [slope_def_field,hgz,sub_zero,sub_zero,div_lt_iff₀ ht.1,zero_mul] at slope_negative
  have f_derivative := (hd t ht.1.le ht.2.le).deriv
  have f_slope : 0≤(f b-f 0)/(b-0) :=
    div_nonneg (sub_nonneg.mpr (minimized b)) (sub_nonneg.mpr hb.le)
  linarith only [f_slope,eq,f_derivative,slope_negative]

private theorem localReplay404_pair_total_line (P V : PairSignMatrix) (t : ℝ) :
    pairOrbitTotal (P+t•V)=pairOrbitTotal P+t•pairOrbitTotal V := by
  ext j
  simp only [pairOrbitTotal,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

private theorem localReplay404_pair_row_line (P V : PairSignMatrix) (i : Fin 3) (t : ℝ) :
    pairOrbitRow (P+t•V) i=pairOrbitRow P i+t•pairOrbitRow V i := by
  unfold pairOrbitRow
  rw [localReplay404_pair_total_line]
  ext j
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

/-- The stationary ratio gives a positive semidefinite second variation in every
pair-matrix direction at an actual global minimizer. -/
theorem pairMinimum_second_variation_nonneg {p K κ : ℝ} {P : PairSignMatrix} (hp : 2<p)
    (state : GlobalPairFailure p K κ P) (context : PairMinimumGradientContext p K κ P)
    (V : PairSignMatrix) :
    0≤(2*K-1)*∑ i, normHessian p (pairOrbitRow P i) (pairOrbitRow V i) +
      normHessian p (pairOrbitTotal P) (pairOrbitTotal V) -
        κ*∑ i, normHessian p (P i) (V i) := by
  let X := pairOrbitRow P
  let U := pairOrbitRow V
  let T := pairOrbitTotal P
  let W := pairOrbitTotal V
  let Xline (i : Fin 3) (t : ℝ) := X i+t•U i
  let Pline (i : Fin 3) (t : ℝ) := P i+t•V i
  let Tline (t : ℝ) := T+t•W
  let F (t : ℝ) := (2*K-1)*(∑ i, lpNorm p (Xline i t)) + lpNorm p (Tline t) -
      κ*(∑ i, lpNorm p (Pline i t))
  let G (t : ℝ) := (2*K-1)*(∑ i, normSlope p (Xline i t) (U i)) + normSlope p (Tline t) W -
      κ*(∑ i, normSlope p (Pline i t) (V i))
  have f_eq (t : ℝ) : F t=pairOrbitCost p (2*K-1) (P+t•V)-κ*pairOrbitMass p (P+t•V) := by
    simp [F, Xline, Pline, Tline, X, U, T, W, pairOrbitCost, pairOrbitMass,
      Fin.sum_univ_three, localReplay404_pair_total_line, localReplay404_pair_row_line, Pi.add_apply, Pi.smul_apply]
  have min : ∀ t, F 0≤F t := by
    intro t
    rw [f_eq,f_eq,zero_smul,add_zero,state.cost,sub_self]
    exact sub_nonneg.mpr (state.minimum _)
  have hp₁ : 1<p := by linarith only [hp]
  have eventually_ne {v : Fin 3→ℝ} (u : Fin 3→ℝ) (nonzero : v≠0) :
      ∀ᶠ t : ℝ in 𝓝 (0:ℝ), v+t•u≠0 := by
    have c : ContinuousAt (fun t : ℝ => v+t•u) (0:ℝ) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    apply c.eventually_ne
    simpa using nonzero
  have row (i : Fin 3) : ∀ᶠ t in 𝓝 (0:ℝ), Xline i t≠0 := eventually_ne (U i) (context.rowNonzero i)
  have pair (i : Fin 3) : ∀ᶠ t in 𝓝 (0:ℝ), Pline i t≠0 := eventually_ne (V i) (context.pairNonzero i)
  have total : ∀ᶠ t in 𝓝 (0:ℝ), Tline t≠0 := eventually_ne W context.totalNonzero
  apply localReplay404_second_derivative_nonneg_at_minimum min (g:=G)
  · filter_upwards [row 0,row 1,row 2,pair 0,pair 1,pair 2,total] with t x₀ x₁ x₂ p₀ p₁ p₂ ty
    have xa := hasDerivAt_lpNorm_line hp₁ (X 0) (U 0) t x₀
    have xb := hasDerivAt_lpNorm_line hp₁ (X 1) (U 1) t x₁
    have xc := hasDerivAt_lpNorm_line hp₁ (X 2) (U 2) t x₂
    have ya := hasDerivAt_lpNorm_line hp₁ (P 0) (V 0) t p₀
    have yb := hasDerivAt_lpNorm_line hp₁ (P 1) (V 1) t p₁
    have yc := hasDerivAt_lpNorm_line hp₁ (P 2) (V 2) t p₂
    have z := hasDerivAt_lpNorm_line hp₁ T W t ty
    simpa only [F,G,Xline,Pline,Tline,Fin.sum_univ_three,Pi.add_def,Pi.sub_def] using
      (((((xa.add xb).add xc).const_mul (2*K-1)).add z).sub (((ya.add yb).add yc).const_mul κ))
  · have x (i : Fin 3) := hasDerivAt_normSlope_line hp (X i) (U i) 0 (row i).self_of_nhds
    have y (i : Fin 3) := hasDerivAt_normSlope_line hp (P i) (V i) 0 (pair i).self_of_nhds
    have z := hasDerivAt_normSlope_line hp T W 0 total.self_of_nhds
    simpa only [G,Xline,Pline,Tline,X,U,T,W,Fin.sum_univ_three,zero_smul,add_zero,Pi.add_def,Pi.sub_def] using
      ((((((x 0).add (x 1)).add (x 2)).const_mul (2*K-1)).add z).sub
        ((((y 0).add (y 1)).add (y 2)).const_mul κ))

open HlawkaSchatten.HessianCertificate

/-- The coordinate entry of the norm Hessian, expressed using the remaining
coordinate power and the total power. -/
theorem normHessian_single_coordinate {p : ℝ} (hp : 2<p) {v : Fin 3→ℝ} (hv : v≠0) (j : Fin 3) :
    normHessian p v (Pi.single j 1) =
      (p-1)*(|v j|^(p-2)*(powerSum p v-|v j|^p)/powerSum p v^(2-1/p)) := by
  have v_square : |v j|^(p-2)*(v j)^2=|v j|^p := by
    by_cases vz : v j=0
    · simp [vz,Real.zero_rpow (show p≠0 by linarith only [hp])]
    · rw [← sq_abs,← Real.rpow_natCast (|v j|) 2,
        ← Real.rpow_add (abs_pos.mpr vz),Nat.cast_ofNat,sub_add_cancel]
  have quad : powerQuad p v (Pi.single j 1) = |v j|^(p-2) := by
    unfold powerQuad
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp
  have pair : powerPair p v (Pi.single j 1) = |v j|^(p-2)*v j := by
    unfold powerPair
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp
  have hcross : crossSum p v (Pi.single j 1) =
      |v j|^(p-2)*(powerSum p v-|v j|^p) := by
    rw [crossSum_eq hp,quad,pair,← v_square]
    ring
  rw [normHessian_cross hp _ _ hv,hcross]

private theorem localReplay404_normHessian_dir_zero (p : ℝ) (v : Fin 3→ℝ) :
    normHessian p v 0=0 := by
  simp [normHessian,powerResidual,radialCoefficient,powerPair]

/-- Varying a single original row gives a four-term curvature bound. -/
theorem pairMinimum_row_curvature {p K κ : ℝ} {P : PairSignMatrix} (hp : 2<p)
    (state : GlobalPairFailure p K κ P) (context : PairMinimumGradientContext p K κ P)
    (i : Fin 3) (d : Fin 3→ℝ) :
    κ*(∑ j : Fin 3, if j=i then 0 else normHessian p (P j) d) ≤
      (2*K-1)*normHessian p (pairOrbitRow P i) d + normHessian p (pairOrbitTotal P) d := by
  classical
  let V (j : Fin 3) : Fin 3→ℝ := if j=i then 0 else d
  have vtotal : pairOrbitTotal V=d := by
    ext j
    fin_cases i <;> simp (config := {decide := true}) [pairOrbitTotal,V,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  have vrow (j : Fin 3) : pairOrbitRow V j=if j=i then d else 0 := by
    rw [pairOrbitRow,vtotal]
    by_cases hj : j=i <;> simp [V,hj]
  have variation := pairMinimum_second_variation_nonneg hp state context V
  rw [vtotal] at variation
  have row_sum : (∑ j, normHessian p (pairOrbitRow P j) (pairOrbitRow V j)) =
      normHessian p (pairOrbitRow P i) d := by
    rw [Finset.sum_eq_single i]
    · rw [vrow,if_pos rfl]
    · intro j _ different
      rw [vrow,if_neg different,localReplay404_normHessian_dir_zero]
    · simp
  have pair_sum : (∑ j, normHessian p (P j) (V j)) =
      ∑ j : Fin 3, if j=i then 0 else normHessian p (P j) d := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : j=i <;> simp [V,eq,localReplay404_normHessian_dir_zero]
  rw [row_sum,pair_sum] at variation
  exact sub_nonneg.mp variation

end HlawkaSchatten.MiddlePrimal
end

section
open Set MeasureTheory

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem localReplay405_positive_part_hlawka (x y z : ℝ) :
    max 0 (x+y)+max 0 (x+z)+max 0 (y+z) ≤ max 0 x+max 0 y+max 0 z+max 0 (x+y+z) := by
  simp only [max_def]
  split_ifs <;> linarith

private theorem localReplay405_taylor_positive_part (f g h : ℝ→ℝ)
    (first : ∀ t, HasDerivAt f (g t) t) (second : ∀ t, HasDerivAt g (h t) t)
    (continuous : Continuous h) {l r x : ℝ} (lo : l≤x) (hi : x≤r) :
    f x=f l+(x-l)*g l+(∫ t in l..r, h t*max 0 (x-t)) := by
  let kernel (t : ℝ) := h t*max 0 (x-t)
  have cont : Continuous kernel := continuous.mul (continuous_const.max (continuous_const.sub continuous_id))
  have split := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cont.intervalIntegrable l x) (cont.intervalIntegrable x r)
  have none : (∫ t in x..r, kernel t)=0 := by
    calc
      _ = ∫ t in x..r, (0:ℝ) := intervalIntegral.integral_congr (fun t ht => by
        rw [uIcc_of_le hi] at ht
        dsimp [kernel]
        rw [max_eq_left (sub_nonpos.mpr ht.1),mul_zero])
      _ = _ := by simp
  have left : (∫ t in l..x, kernel t)=∫ t in l..x, (x-t)*h t :=
    intervalIntegral.integral_congr (fun t ht => by
      rw [uIcc_of_le lo] at ht
      dsimp [kernel]
      rw [max_eq_right (sub_nonneg.mpr ht.2),mul_comm])
  have derivative (t : ℝ) : HasDerivAt (fun s => (x-s)*g s+f s) ((x-t)*h t) t := by
    have rate := (((hasDerivAt_id t).const_sub x).mul (second t)).add (first t)
    exact rate.congr_deriv (by simp only [id_eq]; ring)
  have inc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative t)
    (((continuous_const.sub continuous_id).mul continuous).intervalIntegrable l x)
  rw [left,none,add_zero] at split
  change f x=f l+(x-l)*g l+(∫ t in l..r, kernel t)
  rw [← split,inc]
  ring

/-- Hlawka's inequality for the absolute value of a real scalar. -/
theorem absolute_hlawka_real (x y z : ℝ) :
    |x+y|+|x+z|+|y+z|≤|x|+|y|+|z|+|x+y+z| := by
  have absolute (v : ℝ) : max 0 v+max 0 (-v)=|v| := by
    rcases le_total 0 v with h | h
    · simp [max_eq_right h,max_eq_left (neg_nonpos.mpr h),abs_of_nonneg h]
    · simp [max_eq_left h,max_eq_right (neg_nonneg.mpr h),abs_of_nonpos h]
  have forward := localReplay405_positive_part_hlawka x y z
  have backward := localReplay405_positive_part_hlawka (-x) (-y) (-z)
  simp only [← neg_add] at backward
  linarith only [forward,backward,absolute x,absolute y,absolute z,absolute (x+y+z),
    absolute (x+y),absolute (x+z),absolute (y+z)]

/-- An even smooth convex profile is an absolute-value integral plus a
constant on each symmetric compact interval. -/
theorem scalar_profile_absolute_representation (f g h : ℝ→ℝ)
    (first : ∀ t, HasDerivAt f (g t) t) (second : ∀ t, HasDerivAt g (h t) t)
    (continuous : Continuous h) (even_f : Function.Even f) (even_h : Function.Even h)
    {r x : ℝ} (domain : x∈Icc (-r) r) :
    f x=f (-r)+r*g (-r)+(1/2)*(∫ t in -r..r, h t*|x-t|) := by
  let positive (t : ℝ) := h t*max 0 (x-t)
  let negative (t : ℝ) := h t*max 0 (t-x)
  let reflected (t : ℝ) := h t*max 0 (-x-t)
  have pcont : Continuous positive := continuous.mul (continuous_const.max (continuous_const.sub continuous_id))
  have ncont : Continuous negative := continuous.mul (continuous_const.max (continuous_id.sub continuous_const))
  have reflected_formula : (fun t => reflected (-t))=negative := by
    funext t
    dsimp only [reflected,negative]
    rw [even_h t,show -x-(-t)=t-x by ring]
  have reflect_int := intervalIntegral.integral_comp_neg (f:=reflected) (a:= -r) (b:=r)
  rw [reflected_formula,neg_neg] at reflect_int
  have formula₁ := localReplay405_taylor_positive_part f g h first second continuous domain.1 domain.2
  have formula₂ := localReplay405_taylor_positive_part f g h first second continuous
    (neg_le_neg domain.2) (neg_le.mp domain.1)
  change f x=f (-r)+(x-(-r))*g (-r)+(∫ t in -r..r,positive t) at formula₁
  change f (-x)=f (-r)+(-x-(-r))*g (-r)+(∫ t in -r..r,reflected t) at formula₂
  rw [even_f x,← reflect_int] at formula₂
  have kernels : (fun t => h t*|x-t|)=(fun t => positive t+negative t) := by
    funext t
    dsimp only [positive,negative]
    rw [← mul_add]
    rcases le_total t x with ht | ht
    · rw [abs_of_nonneg (sub_nonneg.mpr ht),max_eq_right (sub_nonneg.mpr ht),
        max_eq_left (sub_nonpos.mpr ht),add_zero]
    · rw [abs_of_nonpos (sub_nonpos.mpr ht),max_eq_left (sub_nonpos.mpr ht),
        max_eq_right (sub_nonneg.mpr ht),zero_add,neg_sub]
  rw [kernels,intervalIntegral.integral_add (pcont.intervalIntegrable _ _) (ncont.intervalIntegrable _ _)]
  linarith only [formula₁,formula₂]

end HlawkaSchatten.MiddlePrimal
end

section
open Set Filter HlawkaSchatten.DiagonalConstruction HlawkaSchatten.HessianCertificate
open scoped Topology

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private noncomputable def originOnAxis : Fin 3 → ℝ := ![1,0,0]
private noncomputable def alongPlane : Fin 3 → ℝ := ![0,1,0]

private noncomputable def planeLine (t : ℝ) : Fin 3 → ℝ := originOnAxis+t•alongPlane

private theorem localReplay408_planeLine_nonzero (t : ℝ) : planeLine t ≠ 0 := by
  intro zero
  have first := congrFun zero (0:Fin 3)
  simp [planeLine,originOnAxis,alongPlane] at first

private theorem localReplay408_planeHessian_formula {p : ℝ} (hp : 2<p) (t : ℝ) :
    normHessian p (planeLine t) alongPlane = (p-1)*(|t|^(p-2)/(1+|t|^p)^(2-1/p)) := by
  have hp₀ : 0<p := by linarith only [hp]
  have pow₀ : p-2≠0 := by linarith only [hp]
  have weights (t : ℝ) : powerSum p (planeLine t)=1+|t|^p := by
    simp [powerSum, Fin.sum_univ_three, planeLine, originOnAxis, alongPlane, Real.zero_rpow hp₀.ne']
  have minors (t : ℝ) : crossSum p (planeLine t) alongPlane=|t|^(p-2) := by
    simp [crossSum,crossSquare,planeLine,originOnAxis,alongPlane,Real.zero_rpow pow₀]
  rw [normHessian_cross hp _ _ (localReplay408_planeLine_nonzero t),weights,minors]

private theorem localReplay408_planeHessian_continuous {p : ℝ} (hp : 2<p) :
    Continuous (fun t => normHessian p (planeLine t) alongPlane) := by
  have hp₀ : 0<p := by linarith only [hp]
  simp_rw [localReplay408_planeHessian_formula hp]
  have high : Continuous (fun t : ℝ => (1+|t|^p)^(2-1/p)) :=
    (continuous_const.add (continuous_abs.rpow_const (fun _ => Or.inr hp₀.le))).rpow_const
      (fun t => Or.inl (show 1+|t|^p≠0 from (by positivity : 0<1+|t|^p).ne'))
  exact continuous_const.mul ((continuous_abs.rpow_const (fun _ => Or.inr (by linarith only [hp]))).div high
    (fun t => (Real.rpow_pos_of_pos (by positivity : 0<1+|t|^p) _).ne'))

private theorem localReplay408_planeDeficit_comp (p K : ℝ) (x y z : Fin 3 → ℝ) (e : Equiv.Perm (Fin 3)) :
    hlawkaDeficit p K (x ∘ e) (y ∘ e) (z ∘ e)=hlawkaDeficit p K x y z := by
  unfold hlawkaDeficit
  change (2*K-1)*(lpNorm p (x∘e)+lpNorm p (y∘e)+lpNorm p (z∘e))+lpNorm p ((x+y+z)∘e) -
    K*(lpNorm p ((x+y)∘e)+lpNorm p ((x+z)∘e)+lpNorm p ((y+z)∘e)) = _
  simp only [lpNorm_comp_equiv]

private theorem localReplay408_plane_profile_formula {p : ℝ} (hp : 0<p) (t : ℝ) :
    lpNorm p (planeLine t)=(1+|t|^p)^(1/p) := by
  simp [lpNorm, Fin.sum_univ_three,Real.norm_eq_abs,planeLine,originOnAxis,alongPlane,Real.zero_rpow hp.ne']

private theorem localReplay408_plane_profile_remainder {p : ℝ} (hp : 2<p) {r : ℝ} (hr : 0<r) :
    0≤lpNorm p (planeLine (-r)) + r*normSlope p (planeLine (-r)) alongPlane := by
  have hp₀ : 0<p := by linarith only [hp]
  let B := 1+r^p
  have bp : 0<B := by dsimp only [B]; positivity
  have powers : powerSum p (planeLine (-r))=B := by
    simp [powerSum,B,Fin.sum_univ_three,planeLine,originOnAxis,alongPlane,
      abs_of_pos hr,Real.zero_rpow hp₀.ne']
  have product : powerPair p (planeLine (-r)) alongPlane= r^(p-2)*(-r) := by
    simp [powerPair,Fin.sum_univ_three,planeLine,originOnAxis,alongPlane,abs_of_pos hr]
  have power : r^(p-2)*r^2=r^p := by
    rw [← Real.rpow_natCast r 2,← Real.rpow_add hr,Nat.cast_ofNat,sub_add_cancel]
  have normPower : lpNorm p (planeLine (-r))=B^(1/p-1)*B := by
    rw [localReplay408_plane_profile_formula hp₀,abs_neg,abs_of_pos hr]
    change B^(1/p)=B^(1/p-1)*B
    rw [← Real.rpow_add_one bp.ne',sub_add_cancel]
  rw [normPower,normSlope,powers,product]
  have ratio : 0≤B^(1/p-1) := Real.rpow_nonneg bp.le _
  have result : B^(1/p-1)*B+r*(B^(1/p-1)*(r^(p-2)*(-r)))= B^(1/p-1) := by
    calc
      _ = B^(1/p-1)*(B-r^(p-2)*r^2) := by ring
      _ = _ := by rw [power]; simp [B]
  exact result.symm ▸ ratio

private theorem localReplay408_plane_norm_absolute_kernel {p : ℝ} (hp : 2<p) {r : ℝ} {X : Fin 3→ℝ}
    (nonzero : X 0≠0) (flat : X 2=0) (domain : X 1/X 0∈Icc (-r) r) :
    lpNorm p X=(lpNorm p (planeLine (-r))+r*normSlope p (planeLine (-r)) alongPlane)*|X 0|+
      (1/2)*(∫ t in -r..r, normHessian p (planeLine t) alongPlane*|X 1-t*X 0|) := by
  let f (t : ℝ) := lpNorm p (planeLine t)
  let g (t : ℝ) := normSlope p (planeLine t) alongPlane
  let h (t : ℝ) := normHessian p (planeLine t) alongPlane
  have hp₁ : 1<p := by linarith only [hp]
  have hp₀ := zero_lt_one.trans hp₁
  have first (t : ℝ) : HasDerivAt f (g t) t :=
    hasDerivAt_lpNorm_line hp₁ originOnAxis alongPlane t (localReplay408_planeLine_nonzero t)
  have second (t : ℝ) : HasDerivAt g (h t) t :=
    hasDerivAt_normSlope_line hp originOnAxis alongPlane t (localReplay408_planeLine_nonzero t)
  have even_f : Function.Even f := by
    intro t
    dsimp only [f]
    rw [localReplay408_plane_profile_formula hp₀,localReplay408_plane_profile_formula hp₀,abs_neg]
  have even_h : Function.Even h := by
    intro t
    dsimp only [h]
    rw [localReplay408_planeHessian_formula hp,localReplay408_planeHessian_formula hp,abs_neg]
  have repr := scalar_profile_absolute_representation f g h first second (localReplay408_planeHessian_continuous hp)
    even_f even_h domain
  have persp : lpNorm p X=|X 0| *f (X 1/X 0) := by
    have vector : X=X 0•planeLine (X 1/X 0) := by
      ext i
      fin_cases i
      · change X 0=X 0*(1+(X 1/X 0)*0)
        ring
      · change X 1=X 0*(0+(X 1/X 0)*1)
        field_simp [nonzero] <;> ring
      · change X 2=X 0*(0+(X 1/X 0)*0)
        rw [flat]
        ring
    conv_lhs => rw [vector,lpNorm_smul hp₀]
  have kernel (t : ℝ) : |X 0| * |X 1/X 0-t|=|X 1-t*X 0| := by
    rw [← abs_mul]
    congr 1
    field_simp [nonzero] <;> ring
  have integrated : |X 0| *(∫ t in -r..r,h t*|X 1/X 0-t|) =
      ∫ t in -r..r,h t*|X 1-t*X 0| := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← kernel t]
    ring
  change lpNorm p X=(f (-r)+r*g (-r))*|X 0|+(1/2)*(∫ t in -r..r,h t*|X 1-t*X 0|)
  rw [persp,repr]
  calc
    _ = (f (-r)+r*g (-r))*|X 0|+(1/2)*(|X 0| *(∫ t in -r..r,h t*|X 1/X 0-t|)) := by ring
    _ = _ := by rw [integrated]

private theorem localReplay408_plane_hlawka_generic_slice {p : ℝ} (hp : 2<p) (X Y Z : Fin 3→ℝ)
    (fx : X 2=0) (fy : Y 2=0) (fz : Z 2=0)
    (n₀ : X 0≠0) (n₁ : Y 0≠0) (n₂ : Z 0≠0)
    (n₃ : (X+Y) 0≠0) (n₄ : (X+Z) 0≠0) (n₅ : (Y+Z) 0≠0)
    (n₆ : (X+Y+Z) 0≠0) : 0≤hlawkaDeficit p 1 X Y Z := by
  let inputs : Fin 7→Fin 3→ℝ := ![X,Y,Z,X+Y,X+Z,Y+Z,X+Y+Z]
  let r := 1+∑ i, |inputs i 1 / inputs i 0|
  have hr : 0<r := by
    have nn : 0≤∑ i, |inputs i 1 / inputs i 0| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [r]
    linarith only [nn]
  have domains (i : Fin 7) : inputs i 1 / inputs i 0 ∈ Icc (-r) r := by
    apply abs_le.mp
    have inside := Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 7))) =>
      abs_nonneg (inputs j 1 / inputs j 0)) (Finset.mem_univ i)
    dsimp only [r]
    linarith only [inside]
  let c := lpNorm p (planeLine (-r))+r*normSlope p (planeLine (-r)) alongPlane
  let h (t : ℝ) := normHessian p (planeLine t) alongPlane
  let L (t : ℝ) (v : Fin 3→ℝ) := v 1-t*v 0
  let k (v : Fin 3→ℝ) (t : ℝ) := h t*|L t v|
  let N (v : Fin 3→ℝ) := c*|v 0|+(1/2)*(∫ t in -r..r, k v t)
  have same (i : Fin 7) (nz : inputs i 0≠0) (plane : inputs i 2=0) :
      lpNorm p (inputs i)=N (inputs i) :=
    localReplay408_plane_norm_absolute_kernel hp nz plane (domains i)
  have eqX : lpNorm p X=N X := same 0 n₀ fx
  have eqY : lpNorm p Y=N Y := same 1 n₁ fy
  have eqZ : lpNorm p Z=N Z := same 2 n₂ fz
  have eqXY : lpNorm p (X+Y)=N (X+Y) := same 3 n₃ (by simp [inputs,fx,fy])
  have eqXZ : lpNorm p (X+Z)=N (X+Z) := same 4 n₄ (by simp [inputs,fx,fz])
  have eqYZ : lpNorm p (Y+Z)=N (Y+Z) := same 5 n₅ (by simp [inputs,fy,fz])
  have eqXYZ : lpNorm p (X+Y+Z)=N (X+Y+Z) := same 6 n₆ (by simp [inputs,fx,fy,fz])
  have hp₁ : 1≤p := by linarith only [hp]
  have l_add (t : ℝ) (a b : Fin 3→ℝ) : L t (a+b)=L t a+L t b := by
    simp only [L,Pi.add_apply]
    ring
  have integrands (t : ℝ) :
      k (X+Y) t+k (X+Z) t+k (Y+Z) t≤k X t+k Y t+k Z t+k (X+Y+Z) t := by
    have H := absolute_hlawka_real (L t X) (L t Y) (L t Z)
    simp only [k,l_add]
    nlinarith only [mul_le_mul_of_nonneg_left H (normHessian_nonneg hp₁ (planeLine t) alongPlane)]
  have cont (v : Fin 3→ℝ) : Continuous (k v) := by
    unfold k L
    exact (localReplay408_planeHessian_continuous hp).mul (continuous_const.sub (continuous_id.mul continuous_const)).abs
  have L₁ := (cont (X+Y)).intervalIntegrable (μ:=MeasureTheory.volume) (-r) r
  have L₂ := (cont (X+Z)).intervalIntegrable (μ:=MeasureTheory.volume) (-r) r
  have L₃ := (cont (Y+Z)).intervalIntegrable (μ:=MeasureTheory.volume) (-r) r
  have R₁ := (cont X).intervalIntegrable (μ:=MeasureTheory.volume) (-r) r
  have R₂ := (cont Y).intervalIntegrable (μ:=MeasureTheory.volume) (-r) r
  have R₃ := (cont Z).intervalIntegrable (μ:=MeasureTheory.volume) (-r) r
  have R₄ := (cont (X+Y+Z)).intervalIntegrable (μ:=MeasureTheory.volume) (-r) r
  have integral := intervalIntegral.integral_mono_on (by linarith only [hr] : -r≤r)
    ((L₁.add L₂).add L₃) (((R₁.add R₂).add R₃).add R₄) (fun t _ => integrands t)
  rw [intervalIntegral.integral_add (L₁.add L₂) L₃,intervalIntegral.integral_add L₁ L₂,
    intervalIntegral.integral_add ((R₁.add R₂).add R₃) R₄,intervalIntegral.integral_add (R₁.add R₂) R₃,
    intervalIntegral.integral_add R₁ R₂] at integral
  have abs_component := mul_le_mul_of_nonneg_left (absolute_hlawka_real (X 0) (Y 0) (Z 0))
    (localReplay408_plane_profile_remainder hp hr)
  unfold hlawkaDeficit
  rw [eqX,eqY,eqZ,eqXY,eqXZ,eqYZ,eqXYZ]
  simp only [N,Pi.add_apply]
  change 0 ≤ _
  have h_abs : c*(|X 0+Y 0|+|X 0+Z 0|+|Y 0+Z 0|)≤
      c*(|X 0|+|Y 0|+|Z 0|+|X 0+Y 0+Z 0|) := abs_component
  linarith only [integral,h_abs]

private theorem localReplay408_plane_hlawka_zero_last {p : ℝ} (hp : 2<p) (X Y Z : Fin 3→ℝ)
    (fx : X 2=0) (fy : Y 2=0) (fz : Z 2=0) :
    0≤hlawkaDeficit p 1 X Y Z := by
  let x (t : ℝ) := X+t•originOnAxis
  let y (t : ℝ) := Y+t•originOnAxis
  let z (t : ℝ) := Z+t•originOnAxis
  have shifted (a k : ℝ) (hk : 0<k) : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), a+k*t≠0 := by
    by_cases zero : a=0
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
      exact (show 0<a+k*t by rw [zero,zero_add]; exact mul_pos hk ht).ne'
    · have cont : ContinuousAt (fun t : ℝ => a+k*t) (0:ℝ) :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      exact (cont.eventually_ne (by simpa using zero)).filter_mono nhdsWithin_le_nhds
  have positive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0≤hlawkaDeficit p 1 (x t) (y t) (z t) := by
    filter_upwards [shifted (X 0) 1 zero_lt_one,shifted (Y 0) 1 zero_lt_one,
      shifted (Z 0) 1 zero_lt_one,shifted (X 0+Y 0) 2 zero_lt_two,shifted (X 0+Z 0) 2 zero_lt_two,
      shifted (Y 0+Z 0) 2 zero_lt_two,shifted (X 0+Y 0+Z 0) 3 (by norm_num)] with t a b c ab ac bc abc
    apply localReplay408_plane_hlawka_generic_slice hp _ _ _
    · change X 2+t*0=0
      simpa only [mul_zero,add_zero] using fx
    · change Y 2+t*0=0
      simpa only [mul_zero,add_zero] using fy
    · change Z 2+t*0=0
      simpa only [mul_zero,add_zero] using fz
    · change X 0+t*1≠0
      simpa only [mul_one,one_mul] using a
    · change Y 0+t*1≠0
      simpa only [mul_one,one_mul] using b
    · change Z 0+t*1≠0
      simpa only [mul_one,one_mul] using c
    · change (X 0+t*1)+(Y 0+t*1)≠0
      rwa [show (X 0+t*1)+(Y 0+t*1)=X 0+Y 0+2*t by ring]
    · change (X 0+t*1)+(Z 0+t*1)≠0
      rwa [show (X 0+t*1)+(Z 0+t*1)=X 0+Z 0+2*t by ring]
    · change (Y 0+t*1)+(Z 0+t*1)≠0
      rwa [show (Y 0+t*1)+(Z 0+t*1)=Y 0+Z 0+2*t by ring]
    · change (X 0+t*1)+(Y 0+t*1)+(Z 0+t*1)≠0
      rwa [show (X 0+t*1)+(Y 0+t*1)+(Z 0+t*1)=X 0+Y 0+Z 0+3*t by ring]
  have hp₀ : 0<p := by linarith only [hp]
  have cx : Continuous x := continuous_const.add (continuous_id.smul continuous_const)
  have cy : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
  have cz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have normContinuous : Continuous (lpNorm p : (Fin 3→ℝ)→ℝ) := continuous_lpNorm hp₀
  have cont : Continuous (fun t => hlawkaDeficit p 1 (x t) (y t) (z t)) := by
    unfold hlawkaDeficit
    have rows := ((normContinuous.comp cx).add (normContinuous.comp cy)).add (normContinuous.comp cz)
    have pairs := ((normContinuous.comp (cx.add cy)).add (normContinuous.comp (cx.add cz))).add
      (normContinuous.comp (cy.add cz))
    have total := normContinuous.comp ((cx.add cy).add cz)
    exact ((continuous_const.mul rows).add total).sub (continuous_const.mul pairs)
  have at_zero : 0≤hlawkaDeficit p 1 (x 0) (y 0) (z 0) :=
    ge_of_tendsto (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) positive
  simpa only [x,y,z,zero_smul,add_zero] using at_zero

/-- The real three-coordinate Hlawka deficit is nonnegative whenever all three
rows lie in the same coordinate plane. -/
theorem plane_hlawka_zero_coordinate {p K : ℝ} (hp : 2<p) (hK : 1≤K)
    (i : Fin 3) (x y z : Fin 3→ℝ) (fx : x i=0) (fy : y i=0) (fz : z i=0) :
    0≤hlawkaDeficit p K x y z := by
  let e := Equiv.swap i (2:Fin 3)
  have ei : e 2=i := Equiv.swap_apply_right _ _
  have nonnegative := localReplay408_plane_hlawka_zero_last hp (x∘e) (y∘e) (z∘e)
    (by simpa only [Function.comp_apply,ei] using fx)
    (by simpa only [Function.comp_apply,ei] using fy)
    (by simpa only [Function.comp_apply,ei] using fz)
  rw [localReplay408_planeDeficit_comp] at nonnegative
  have hp₁ : 1≤p := by linarith only [hp]
  have reserve := mul_nonneg (sub_nonneg.mpr hK) (pairGapSum_nonneg hp₁ x y z)
  rw [hlawkaDeficit_eq] at nonnegative ⊢
  nlinarith only [nonnegative,reserve]

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem localReplay409_coordinate_curvature_pos {p : ℝ} (hp : 2<p) {v : Fin 3→ℝ}
    (hv : v≠0) {j k : Fin 3} (different : k≠j) (hj : v j≠0) (hk : v k≠0) :
    0<normHessian p v (Pi.single j 1) := by
  rw [normHessian_single_coordinate hp hv]
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 0<p-1 := by linarith only [hp]
  have hmain := Real.rpow_pos_of_pos (abs_pos.mpr hj) (p-2)
  have htail := Real.rpow_pos_of_pos (abs_pos.mpr hk) p
  let rest := (Finset.univ : Finset (Fin 3)).erase j
  have rest_eq : (∑ i ∈ rest, |v i|^p)+|v j|^p=powerSum p v :=
    Finset.sum_erase_add _ (fun i => |v i|^p) (Finset.mem_univ j)
  have rest_ge : |v k|^p≤∑ i ∈ rest, |v i|^p :=
    Finset.single_le_sum (fun i _ => Real.rpow_nonneg (abs_nonneg (v i)) p)
      (Finset.mem_erase.mpr ⟨different,Finset.mem_univ k⟩)
  have tail_pos : 0<powerSum p v-|v j|^p := by linarith only [rest_eq,rest_ge,htail]
  exact mul_pos hp₁ (div_pos (mul_pos hmain tail_pos)
    (Real.rpow_pos_of_pos (powerSum_pos hp₀ hv) _))

/-- If a row and the total both vanish in a coordinate, each pair involving that
row either vanishes in the same coordinate or is carried by that coordinate alone. -/
theorem pairMinimum_cancellation_support {p K κ : ℝ} {P : PairSignMatrix}
    (hp : 2<p) (hκ : 0<κ) (state : GlobalPairFailure p K κ P)
    (context : PairMinimumGradientContext p K κ P)
    (i j : Fin 3) (rowZero : pairOrbitRow P i j=0) (totalZero : pairOrbitTotal P j=0)
    (r : Fin 3) (different : r≠i) :
    P r j=0 ∨ ∀ k, k≠j → P r k=0 := by
  have hp₁ : 1≤p := by linarith only [hp]
  have pow_nonzero : p-2≠0 := by linarith only [hp]
  let d : Fin 3→ℝ := Pi.single j 1
  let values (s : Fin 3) := if s=i then 0 else normHessian p (P s) d
  have upper := pairMinimum_row_curvature hp state context i d
  have eraseH {v : Fin 3→ℝ} (hv : v≠0) (zero : v j=0) : normHessian p v d=0 := by
    change normHessian p v (Pi.single j 1)=0
    rw [normHessian_single_coordinate hp hv,zero,abs_zero,Real.zero_rpow pow_nonzero,zero_mul,zero_div,mul_zero]
  rw [eraseH (context.rowNonzero i) rowZero,eraseH context.totalNonzero totalZero,mul_zero,add_zero] at upper
  have sum_upper : (∑ s,values s)≤0 := by
    apply le_of_mul_le_mul_left _ hκ
    simpa only [values,mul_zero] using upper
  have term_nonneg (s : Fin 3) : 0≤values s := by
    by_cases eq : s=i
    · simp [values,eq]
    · simpa only [values,if_neg eq] using normHessian_nonneg hp₁ (P s) d
  have sum_zero := le_antisymm sum_upper (Finset.sum_nonneg fun s _ => term_nonneg s)
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => term_nonneg s)).mp sum_zero r (Finset.mem_univ r)
  have target : normHessian p (P r) d=0 := by simpa only [values,if_neg different] using h
  by_cases zero : P r j=0
  · exact Or.inl zero
  · refine Or.inr (fun k diff => ?_)
    by_contra nonzero
    exact (localReplay409_coordinate_curvature_pos hp (context.pairNonzero r) diff zero nonzero).ne' target

private theorem localReplay409_fin3_three_indices :
    ∀ a b c : Fin 3, a≠b → a≠c → b≠c → ∀ d : Fin 3, d=a ∨ d=b ∨ d=c := by decide

private theorem localReplay409_gradient_zero_coordinate {p : ℝ} (hp : 1<p) {v : Fin 3→ℝ} {j : Fin 3}
    (zero : v j=0) : pairMinimumGradient p v j=0 := by
  simp [pairMinimumGradient,zero,Real.zero_rpow (show p-1≠0 by linarith only [hp])]

private theorem localReplay409_gradient_neg_coordinate {p : ℝ} (hp : 1<p) (v : Fin 3→ℝ) (j : Fin 3) :
    pairMinimumGradient p (-v) j= -pairMinimumGradient p v j := by
  by_cases zero : v j=0
  · rw [localReplay409_gradient_zero_coordinate hp zero,localReplay409_gradient_zero_coordinate hp (v:= -v)
      (show (-v) j=0 by simp [zero]),neg_zero]
  rcases lt_or_gt_of_ne zero with neg | pos
  · simp [pairMinimumGradient,lpNorm_neg,neg_nonneg.mpr neg.le,not_le.mpr neg]
  · simp [pairMinimumGradient,lpNorm_neg,pos.le,not_le.mpr (neg_neg_of_pos pos)]

/-- At a strict failure minimum, a zero coordinate of the total is nonzero in
each original row. Curvature handles the axis-supported case of the pair vectors. -/
theorem pairMinimum_no_shared_coordinate_zero {p K κ : ℝ} {P : PairSignMatrix}
    (hp : 2<p) (hK : 1<K) (hκ : 0<κ) (state : GlobalPairFailure p K κ P)
    (context : PairMinimumGradientContext p K κ P)
    (i j : Fin 3) (totalZero : pairOrbitTotal P j=0) : pairOrbitRow P i j≠0 := by
  intro rowZero
  have hp₁ : 1<p := by linarith only [hp]
  have pi_zero : P i j=0 := by
    have point : pairOrbitTotal P j-P i j=0 := rowZero
    linarith only [point,totalZero]
  have total_sum : (∑ r, P r j)=0 := by
    rw [Fin.sum_univ_three]
    change (1/2:ℝ)*(P 0 j+P 1 j+P 2 j)=0 at totalZero
    linarith only [totalZero]
  by_cases flat : ∀ r, P r j=0
  · have row_flat (r : Fin 3) : pairOrbitRow P r j=0 := by
      change pairOrbitTotal P j-P r j=0
      rw [totalZero,flat r,sub_self]
    exact state.negative.not_ge (plane_hlawka_zero_coordinate hp hK.le j
      (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2) (row_flat 0) (row_flat 1) (row_flat 2))
  push_neg at flat
  obtain ⟨s,hs⟩ := flat
  have si : s≠i := by
    rintro rfl
    exact hs pi_zero
  have others (r : Fin 3) (ri : r≠i) : P r j≠0 := by
    intro zero
    have sr : s≠r := by
      rintro rfl
      exact hs zero
    rw [Finset.sum_eq_single s] at total_sum
    · exact hs total_sum
    · intro q _ qs
      rcases localReplay409_fin3_three_indices s i r si sr (Ne.symm ri) q with eq | eq | eq
      · exact (qs eq).elim
      · simpa only [eq] using pi_zero
      · simpa only [eq] using zero
    · simp
  have support (r : Fin 3) (ri : r≠i) (k : Fin 3) (kj : k≠j) : P r k=0 := by
    have restriction := pairMinimum_cancellation_support hp hκ state context i j rowZero totalZero r ri
    exact (restriction.resolve_left (others r ri)) k kj
  have half_total (k : Fin 3) : pairOrbitTotal P k=(1/2:ℝ)*P i k := by
    by_cases kj : k=j
    · subst k
      rw [totalZero,pi_zero,mul_zero]
    · have eq : (∑ r, P r k)=P i k := by
        rw [Finset.sum_eq_single i]
        · intro r _ ri
          exact support r ri k kj
        · simp
      simpa only [pairOrbitTotal,Fin.sum_univ_three,Pi.smul_apply,Pi.add_apply,smul_eq_mul] using
        congrArg (fun u : ℝ => (1/2:ℝ)*u) eq
  have row_neg : pairOrbitRow P i= -pairOrbitTotal P := by
    ext k
    change pairOrbitTotal P k-P i k= -pairOrbitTotal P k
    linarith only [half_total k]
  obtain ⟨k,hk⟩ : ∃ k, pairOrbitTotal P k≠0 := by
    by_contra! all
    exact context.totalNonzero (funext all)
  have kj : k≠j := by
    rintro rfl
    exact hk totalZero
  have gradients_zero : (∑ r : Fin 3, if r=i then 0 else pairMinimumGradient p (P r) k)=0 := by
    apply Finset.sum_eq_zero
    intro r _
    by_cases ri : r=i
    · simp [ri]
    · rw [if_neg ri,localReplay409_gradient_zero_coordinate hp₁ (support r ri k kj)]
  have eq := context.stationary i k
  rw [row_neg,localReplay409_gradient_neg_coordinate hp₁,gradients_zero,mul_zero,zero_sub] at eq
  have factor : (2*K-1:ℝ)≠0 := by linarith only [hK]
  field_simp [factor] at eq
  have contradiction : (2*K-2)*pairMinimumGradient p (pairOrbitTotal P) k=0 := by linarith only [eq]
  have vanished := (mul_eq_zero.mp contradiction).resolve_left (by linarith only [hK])
  have nonvanishing := Real.rpow_pos_of_pos
    (div_pos (abs_pos.mpr hk) (lpNorm_pos (zero_lt_one.trans hp₁) context.totalNonzero)) (p-1)
  unfold pairMinimumGradient at vanished
  split_ifs at vanished <;> linarith only [vanished,nonvanishing]

end HlawkaSchatten.MiddlePrimal
end

theorem solution {p K κ : ℝ} {P : PairSignMatrix}
    (hp : 2<p) (hK : 1<K) (hκ : 0<κ) (state : GlobalPairFailure p K κ P)
    (context : PairMinimumGradientContext p K κ P)
    (i j : Fin 3) (totalZero : pairOrbitTotal P j=0) : pairOrbitRow P i j≠0 := by
  exact pairMinimum_no_shared_coordinate_zero hp hK hκ state context i j totalZero

#print axioms solution
