-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_341_61d20_123d40
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T19:19:48.641752+00:00
-- url     : https://prove2.me/submissions/7b8f148c-8f22-4bbe-a39d-e932c3b1776f

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false

section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem lpNorm_lower_exponent_bound_three {r p : ℝ} (hr : 0<r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm r v≤(3:ℝ)^(1/r-1/p)*lpNorm p v := by
  have hp := hr.trans_le hrp
  have hRatio : 1≤p/r := (le_div_iff₀ hr).mpr (by simpa using hrp)
  have hProduct : r*(p/r)=p := by field_simp
  have hS := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun i ↦ ‖v i‖^r) hRatio
    (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (v i)) _)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    ←Real.rpow_mul (norm_nonneg _),hProduct] at hS
  rw [←lpNorm_rpow hr,←lpNorm_rpow hp,←Real.rpow_mul (lpNorm_nonneg r v),hProduct] at hS
  have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg r v) _) hS
    (show 0≤1/p by positivity)
  have inverse : p*(1/p)=1 := by field_simp
  have loss : (p/r-1)*(1/p)=1/r-1/p := by field_simp
  rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg (lpNorm_nonneg p v) _),
    ←Real.rpow_mul (lpNorm_nonneg r v),
    ←Real.rpow_mul (lpNorm_nonneg p v),←Real.rpow_mul (show (0:ℝ)≤3 by norm_num),
    inverse,loss,Real.rpow_one,Real.rpow_one] at hRoot

theorem lpNorm_decreases_exponent_three {r p : ℝ} (hr : 1≤r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm p v≤lpNorm r v := by
  have hr₀ := zero_lt_one.trans_le hr
  have hp := hr₀.trans_le hrp
  by_cases zero : v=0
  · rw [zero,lpNorm_zero hp,lpNorm_zero hr₀]
  have hN := lpNorm_pos hr₀ zero
  have hBound (j : Fin 3) : ‖v j‖/lpNorm r v≤1 := (div_le_one hN).mpr (norm_apply_le_lpNorm hr v j)
  have mass : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^r)=1 := by
    simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hr₀]
    exact div_self (Real.rpow_pos_of_pos hN _).ne'
  have bound : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^p)≤1 :=
    (Finset.sum_le_sum (fun j _ ↦ Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (norm_nonneg _) hN.le) (hBound j) hr₀.le hrp)).trans_eq mass
  simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hp] at bound
  have powers := (div_le_one (Real.rpow_pos_of_pos hN p)).mp bound
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg p v) hN.le hp).mp powers

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem ordinary_pair_projection {r p b loss : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (hpb : p ≤ b)
    (ordinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (loss_bound : (3 : ℝ) ^ (1 / r - 1 / b) ≤ loss)
    (P : PairSignMatrix) (coefficient : Fin 3 → ℝ)
    (growth : ∀ i, coefficient i * lpNorm p (P i) ≤ lpNorm r (P i)) :
    ∑ i, coefficient i * lpNorm p (P i) ≤ loss *
      (lpNorm p (pairOrbitRow P 0) + lpNorm p (pairOrbitRow P 1) +
        lpNorm p (pairOrbitRow P 2) + lpNorm p (pairOrbitTotal P)) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp : 0 < p := hr₀.trans_le hrp
  have loss_exponent : 1 / r - 1 / p ≤ 1 / r - 1 / b :=
    sub_le_sub_left (one_div_le_one_div_of_le hp hpb) _
  have factor := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    loss_exponent).trans loss_bound
  have bound (v : Fin 3 → ℝ) : lpNorm r v ≤ loss * lpNorm p v :=
    (lpNorm_lower_exponent_bound_three hr₀ hrp v).trans
      (mul_le_mul_of_nonneg_right factor (lpNorm_nonneg p v))
  have ordinary_bound := ordinary (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)
  have deficit : 0 ≤ hlawkaDeficit r 1 (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2) := by
    unfold hlawkaDeficit
    simp only [tripleGap, pairGapSum, pairGap] at ordinary_bound
    linarith only [ordinary_bound]
  rw [pair_orbit_cost_eq_deficit] at deficit
  simp only [pairOrbitCost] at deficit
  have mass : ∑ i, coefficient i * lpNorm p (P i) ≤ pairOrbitMass r P :=
    Finset.sum_le_sum (fun i _ ↦ growth i)
  simp only [pairOrbitMass, Fin.sum_univ_three] at mass ⊢
  simp only [mul_add]
  linarith only [mass, deficit, bound (pairOrbitRow P 0), bound (pairOrbitRow P 1),
    bound (pairOrbitRow P 2), bound (pairOrbitTotal P)]

end HlawkaSchatten.DiagonalConstruction

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def ordinaryPairProjectionRow (coefficient : Fin 3 → ℚ) (loss : ℚ) : Row 16 :=
  asRow ((fun t ↦ coefficient 0 * pairNormForm 0 t) +
    (fun t ↦ coefficient 1 * pairNormForm 1 t) + (fun t ↦ coefficient 2 * pairNormForm 2 t) -
    (fun t ↦ loss * (rowForm 0 + rowForm 1 + rowForm 2 + totalNormForm) t))

theorem ordinaryPairProjectionRow.sound {r p b : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p) (hpb : p ≤ b)
    (ordinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (P : PairSignMatrix) (coefficient : Fin 3 → ℚ) (loss : ℚ)
    (loss_bound : (3 : ℝ) ^ (1 / r - 1 / b) ≤ loss)
    (growth : ∀ i, (coefficient i : ℝ) * lpNorm p (P i) ≤ lpNorm r (P i)) :
    (ordinaryPairProjectionRow coefficient loss).eval (chartPoint p (pairOrbitRow P)) ≤
      (ordinaryPairProjectionRow coefficient loss).bound := by
  have projection := ordinary_pair_projection hr hrp hpb ordinary loss_bound P
    (fun i ↦ (coefficient i : ℝ)) growth
  rw [Fin.sum_univ_three] at projection
  simp only [ordinaryPairProjectionRow, asRow_eval, asRow_bound, dot_sub, dot_add, dot_mul_const,
    dot_pairNorm, dot_row, dot_totalNorm, pairOrbit_pair_eq, pairOrbit_total_eq, Rat.cast_zero]
  exact sub_nonpos.mpr projection

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay88_anchorFacts :
    (55517/50000 : ℝ)<cyclicRatio (61/20 : ℝ) (86099/100000 : ℝ) ∧
    scalarEnvelope (61/20 : ℝ) (821631/1000000 : ℝ)<cyclicRatio (61/20 : ℝ) (86099/100000 : ℝ) ∧
    (10899/15625 : ℝ)*(3:ℝ)^(1/(61/20 : ℝ))≤1 := by
  let v0 : ℝ := (61/20 : ℝ)
  have h0 : (⟨(61/20:ℚ), (61/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61/20:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86099/100000 : ℝ)
  have h8 : (⟨(86099/100000:ℚ), (86099/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86099/100000:ℚ)
  let v10 : ℝ := (13901/100000 : ℝ)
  have h10 : (⟨(13901/100000:ℚ), (13901/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13901/100000:ℚ)
  let v12 : ℝ := (113901/100000 : ℝ)
  have h12 : (⟨(113901/100000:ℚ), (113901/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113901/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(20/61:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (821631/1000000 : ℝ)
  have h16 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (821631/1000000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(316748255567/500000000000:ℚ), (6334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86099/100000:ℚ) (6334965111340,6334965111343)) (right:=powerIntervalFromScaled (86099/100000:ℚ) (6334965111340,6334965111343)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(24338310767/10000000000000:ℚ), (2433831077/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13901/100000:ℚ) (24338310767,24338310770)) (right:=powerIntervalFromScaled (13901/100000:ℚ) (24338310767,24338310770)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(82821193907309/10000000000000:ℚ), (5176324619207/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82821193907309,82821193907312)) (right:=powerIntervalFromScaled (2:ℚ) (82821193907309,82821193907312)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2746213485431/5000000000000:ℚ), (1098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (5492426970862,5492426970865)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (5492426970862,5492426970865)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(1316748255567/500000000000:ℚ), (26334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(24338310767/5000000000000:ℚ), (2433831077/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(82869870528843/10000000000000:ℚ), (20717467632213/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7746213485431/5000000000000:ℚ), (3098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7746213485431/10000000000000:ℚ), (7746213485433/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2747322133143/2000000000000:ℚ), (6868305332859/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1316748255567/500000000000:ℚ) (13736610665715,13736610665718)) (right:=powerIntervalFromScaled (26334965111343/10000000000000:ℚ) (13736610665715,13736610665718)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20003853215837/10000000000000:ℚ), (125024082599/62500000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82869870528843/10000000000000:ℚ) (20003853215837,20003853215840)) (right:=powerIntervalFromScaled (20717467632213/2500000000000:ℚ) (20003853215837,20003853215840)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9196781937567/10000000000000:ℚ), (9196781937571/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7746213485431/10000000000000:ℚ) (9196781937567,9196781937570)) (right:=powerIntervalFromScaled (7746213485433/10000000000000:ℚ) (9196781937568,9196781937571)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(291248746909/200000000000:ℚ), (14562437345457/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14336171848731/10000000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14336171848731,14336171848734)) (right:=powerIntervalFromScaled (3:ℚ) (14336171848731,14336171848734)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16329043097423/10000000000000:ℚ), (16329043097427/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5443014365807/10000000000000:ℚ), (5443014365809/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(396241438173/1000000000000:ℚ), (3962414381733/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5437562654543/10000000000000:ℚ), (108751253091/200000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(803218062429/10000000000000:ℚ), (803218062433/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6037585618267/10000000000000:ℚ), (603758561827/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(1387934724121/1250000000000:ℚ), (11103477792989/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(178369/1000000:ℚ), (178369/1000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(803218062429/5000000000000:ℚ), (803218062433/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(138792477677/125000000000:ℚ), (1387924776777/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (1387934724121/1250000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(1387924776777/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7168085924367/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86099/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num] using ((by norm_num : (55517/50000 : ℝ)<(1387934724121/1250000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (1387924776777/1250000000000 : ℝ)<(1387934724121/1250000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(10899/15625 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay88_rateCell0 (p : ℝ) (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
    0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86099/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86099/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86099/100000 : ℝ) := by
  have hpI : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86099/100000 : ℝ)
  have h6 : (⟨(86099/100000:ℚ), (86099/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86099/100000:ℚ)
  let v8 : ℝ := (13901/100000 : ℝ)
  have h8 : (⟨(13901/100000:ℚ), (13901/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13901/100000:ℚ)
  let v10 : ℝ := (113901/100000 : ℝ)
  have h10 : (⟨(113901/100000:ℚ), (113901/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113901/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(50/153:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (821631/1000000 : ℝ)
  have h14 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (821631/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (20/61 : ℝ)
  have h18 : (⟨(20/61:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (20/61:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (10/9333:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3162745254957/5000000000000:ℚ), (6334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86099/100000:ℚ) (6325490509914,6334965111343)) (right:=powerIntervalFromScaled (86099/100000:ℚ) (6325490509914,6334965111343)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(23862772047/10000000000000:ℚ), (2433831077/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13901/100000:ℚ) (23862772047,24338310770)) (right:=powerIntervalFromScaled (13901/100000:ℚ) (23862772047,24338310770)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(82821193907309/10000000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82821193907309,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (82821193907309,83397260867291)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5481646928103/10000000000000:ℚ), (1098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (5481646928103,5492426970865)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (5481646928103,5492426970865)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13162745254957/5000000000000:ℚ), (26334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(23862772047/5000000000000:ℚ), (2433831077/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(82868919451403/10000000000000:ℚ), (83445937488831/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15481646928103/10000000000000:ℚ), (3098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7740823464051/10000000000000:ℚ), (7746213485433/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6860376274679/5000000000000:ℚ), (6868305332859/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13162745254957/5000000000000:ℚ) (13720752549358,13734990123056)) (right:=powerIntervalFromScaled (26334965111343/10000000000000:ℚ) (13722366121467,13736610665718)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19958504610813/10000000000000:ℚ), (80197357089/40000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82868919451403/10000000000000:ℚ) (19958504610813,20003777943621)) (right:=powerIntervalFromScaled (83445937488831/10000000000000:ℚ) (20003814098512,20049339272250)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(4597341647059/5000000000000:ℚ), (919929881777/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7740823464051/10000000000000:ℚ) (9194683294118,9197206459393)) (right:=powerIntervalFromScaled (7746213485433/10000000000000:ℚ) (9196781937568,9199298817770)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14529424394783/10000000000000:ℚ), (7306209772433/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14319306287399/10000000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14336171848734)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14336171848734)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(1630983305441/1000000000000:ℚ), (16329043097427/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(679576377267/1250000000000:ℚ), (5443014365809/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3957752862359/10000000000000:ℚ), (3966994045137/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2693790227567/5000000000000:ℚ), (5470575605217/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(80070118223/1000000000000:ℚ), (402658352941/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-748361945119/5000000000000:ℚ), (-1496723890237/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86099, 50000, -1⟩ ⟨86099, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-474084681299/5000000000000:ℚ), (-189350255273/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-58027964991/200000000000:ℚ), (-2887591392913/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1102125048139/10000000000000:ℚ), (-1096485748397/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(2419881494269/2500000000000:ℚ), (4841562175693/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13162745254957, 10000000000000, 1⟩ ⟨26334965111343, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-431409975981/400000000000:ℚ), (-10776011725473/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4933023514983/2500000000000:ℚ), (-19732094059931/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13901, 12500, -3⟩ ⟨13901, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-24012291869/5000000000000:ℚ), (-2942890391/625000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-24012291869/2500000000000:ℚ), (-2942890391/312500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(1793977407733/312500000000:ℚ), (5780657623659/1000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(2865561393999/500000000000:ℚ), (28856201872039/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(174799245033939/10000000000000:ℚ), (176599955456879/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(20947603957033/10000000000000:ℚ), (21310758801489/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(10573374913507/5000000000000:ℚ), (2652017342437/1250000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨82868919451403, 80000000000000, 3⟩ ⟨83445937488831, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-268534782463/10000000000000:ℚ), (6560358979/400000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(50218371789/2500000000000:ℚ), (210111161209/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(19875190469/2500000000000:ℚ), (41675486267/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(8566335017/2000000000000:ℚ), (22798889851/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6033005954863/10000000000000:ℚ), (6042247137641/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(1753122077889/2000000000000:ℚ), (4414592508449/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(1050747694301/1000000000000:ℚ), (5474629187/5000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(184208898117/200000000000:ℚ), (9667302798187/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(1850655316187/2000000000000:ℚ), (9712900577889/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(1451301158027/5000000000000:ℚ), (74817993631/250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(30919288702701/10000000000000:ℚ), (6692546563591/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-491159724559/2500000000000:ℚ), (-392927779647/2000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨821631, 500000, -1⟩ ⟨821631, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1079063567269/10000000000000:ℚ), (-538472839067/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-825483628961/2500000000000:ℚ), (-821171079577/2500000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6671665173421/10000000000000:ℚ), (3342392735221/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (6671665173421,6684785470442)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (6671665173421,6684785470442)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-825483628961/2500000000000:ℚ), (-821171079577/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7740823464051/5000000000000:ℚ), (7746213485433/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-66650178821/312500000000:ℚ), (-265023382431/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2560770203473/10000000000000:ℚ), (-79806547359/312500000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7740823464051, 5000000000000, -1⟩ ⟨7746213485433, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(6578184269/156250000000:ℚ), (17623325761/400000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(178369/1000000:ℚ), (178369/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(205005808061/1250000000000:ℚ), (1640869730827/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(69046578259/10000000000000:ℚ), (14458790899/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(69046578259/10000000000000:ℚ), (14458790899/2000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(32056119161/5000000000000:ℚ), (32426749839/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(32056119161/2500000000000:ℚ), (32426749839/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(53232731157/100000000000:ℚ), (5638077564217/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (821631/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7306209772433/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(919929881777/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (30919288702701/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(5638077564217/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(821631/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7306209772433/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (919929881777/1000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(30919288702701/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (5638077564217/10000000000000 : ℝ)≤(30919288702701/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary61d20To153d50 (p : ℝ) (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
    1<affineFrameK (61/20 : ℝ) (55517/50000 : ℝ) (0 : ℝ) p ∧ affineFrameK (61/20 : ℝ) (55517/50000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (10899/15625 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (61/20 : ℝ) (153/50 : ℝ),
      0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86099/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86099/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86099/100000 : ℝ) := by
    intro x hx
    exact localReplay88_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay88_anchorFacts.1 localReplay88_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(61/20 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(10899/15625 : ℝ))).trans localReplay88_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def SupportCertificate.PackedValid {n : ℕ} (s : SupportCertificate n) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    (s.weights i ≠ 0 → (s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0)) ∧
  (List.ofFn s.powers).sum ≤ 1

instance instPackedSupportValid {n : ℕ} (s : SupportCertificate n) :
    Decidable s.PackedValid := by
  unfold SupportCertificate.PackedValid
  infer_instance

theorem packedSupportCertificate_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {coefficients : Fin 3 → ℤ}
    (h : (packedSupportCertificate grid hn q coefficients).PackedValid) :
    (packedSupportCertificate grid hn q coefficients).Valid grid q := by
  let s := packedSupportCertificate grid hn q coefficients
  refine ⟨fun i => ⟨(h.1 i).1, ?_⟩, ?_⟩
  · by_cases hz : s.weights i = 0
    · refine Or.inl ⟨hz, ?_⟩
      change (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q) = 0
      rw [if_pos hz]
    · have checked := (h.1 i).2 hz
      refine Or.inr ⟨checked.1, checked.2, ?_⟩
      change supportPowerUpper grid (s.cells i) q ≤
        (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q)
      rw [if_neg hz]
  · simpa only [List.sum_ofFn] using h.2

theorem decodeChartSupport_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {word index : ℕ}
    (h : (decodeChartSupport grid hn q word index).witness.PackedValid) :
    (decodeChartSupport grid hn q word index).witness.Valid grid q := by
  exact packedSupportCertificate_valid_of_packed h

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP153D50N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10232977401150, 10232977401153), (10467701303804, 10467701303807), (10704158040262, 10704158040265),
  (10942334252950, 10942334252953), (11182216882906, 11182216882909), (11423793158860, 11423793158863), (11667050586859, 11667050586862),
  (11911976940412, 11911976940415), (12158560251118, 12158560251121), (12406788799741, 12406788799744), (12656651107715, 12656651107718),
  (12908135929050, 12908135929053), (13161232242612, 13161232242615), (13415929244750, 13415929244753), (13672216342267, 13672216342270),
  (13930083145700, 13930083145703), (14189519462894, 14189519462897), (14450515292857, 14450515292860), (14713060819882, 14713060819885),
  (14977146407916, 14977146407919), (15242762595166, 15242762595169), (15509900088926, 15509900088929), (15778549760622, 15778549760625),
  (16048702641054, 16048702641057), (16320349915826, 16320349915829), (16593482920963, 16593482920966), (16868093138695, 16868093138698),
  (17144172193405, 17144172193408), (17421711847736, 17421711847739), (17700703998839, 17700703998842), (17981140674770, 17981140674773),
  (18263014031009, 18263014031012), (18546316347119, 18546316347122), (18831040023520, 18831040023523), (19117177578380, 19117177578383),
  (19404721644615, 19404721644618), (19693664966997, 19693664967000), (19984000399364, 19984000399367), (20275720901923, 20275720901926),
  (20568819538648, 20568819538651), (20863289474763, 20863289474766), (21159123974313, 21159123974316), (21456316397815, 21456316397818),
  (21754860199983, 21754860199986), (22054748927533, 22054748927536), (22355976217054, 22355976217057), (22658535792945, 22658535792948),
  (22962421465431, 22962421465434), (23267627128621, 23267627128624), (23574146758645, 23574146758648), (23881974411836, 23881974411839),
  (24191104222977, 24191104222980), (24501530403591, 24501530403594), (24813247240295, 24813247240298), (25126249093189, 25126249093192),
  (25440530394307, 25440530394310), (25756085646102, 25756085646105), (26072909419980, 26072909419983), (26390996354878, 26390996354881),
  (26710341155879, 26710341155882), (27030938592869, 27030938592872), (27352783499228, 27352783499231), (27675870770565, 27675870770568),
  (28000195363480, 28000195363483)
]

def supportGrid310SharedP153D50N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP153D50N64[i.val]!⟩

theorem supportGridValid310SharedP153D50N64 : supportGrid310SharedP153D50N64.Valid (153/103:ℚ) (153/103:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase341

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay425_supportWords : Array ℕ := #[524244209774229181498066225174435072856442652852422516596556258564312909105532593983642233315766826781112689114146611782056892970559590033528996609181339338117115894324936893299394971045816776388847352830658213445539775704161921515085064197729410169234031659345324534776590570978124267430673501121404459685117210525181872564695333424130397088562812149980024244676515932010331449657915945619336398094081149098221747,
  998941622351633022268375477075280394729915300610404964063462111651569973353619531990676912190956560984746773119358909559435700491169917499796034515872040817626136161080758166161903531672875725847635515688918463226815386860302067760191424937485256565738226229452847470837316102774940517954886812352435755875836739435361508791501819081667981943837188935212684233610439630861965788863262827484052187951661795960132509,
  853146978829415606315307771324636562035137534331094961877914019233771974568182729229414392164512152692345079440537984903812572242]

private def localReplay425_model : ClippedChartReplay 64 37 9 1 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) localReplay425_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(3247067338237/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2551578865357/10000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ)]

private def localReplay425_tree : ClippedChartTree 37 9 1 :=
  .split 1 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3179319831322902934732863520992241083322166383446096037584215008608089610900016632794547577226297503290530957302266218915974613600913368990613289808613239866956157152853475442546751698928828861977749602567212379017757529294734294077033721484931328 (-1830918173461758665229/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3090933059978981910711251628409860962774766673701067204697478965678595994810291461037494049840122193784869098197239643476888511744537670506066721059513980821597322398555984087481488436844444602146771088189723192749960253575351298928749308550496384 (-89000881917642987/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2943075778630225753082584533552668711421886502500675121815529449031581650508260631516180148977118442127943424802881650442019418241803174557972958633928147059470079284660565835687159462728498037887864378477794489428186134595534764167923550555250816 (-105929317810617489/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3152084612888050461831422227255352851967253622530859831795418862758794947374342697197656593858028921134597302226957797439326763550693796189004517103960715849491229300713748329346299599938855672481994229908760112789793284201025927847386523335270528 (-907616902298020821/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3002015139610391615089681402609987059073404419842216566354245521631513046437004984554975586196786969530113968167233944585112321826179270058038735852667761951720148867517397481579713969892210779842261983784555027172471910273298460290544258995781892 (-108050704995335367/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2966812503476983282906962182257398416831562574820408578456939548122378843708840383393094199721755541176898311031598577452063826708678608200552539858026164531545052849834158946657264599327448591401459360597273948700418440941572216892137816096034944 (-85426931935548069/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3162962176088725381732329486849745101307398377723960295800743237913084621615142362093199145922004585142104147344552745714962087917895176247688156355036236849986148646238766117339637709228899033124932729757239739645979113058781653611032774156288262 (-910749001788430827/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3152484511425503554347451758738409580710508227521079169866812085568800348934689240632434742098196953351401912710143141720454287631318980443826825260226643641238539807768444830712031252154242901902929875689930252839488868946945040225372238238683264 (-907732069015183227/250000000000000000:ℚ) true))

private theorem localReplay425_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay425_model.capPower j) (localReplay425_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def localReplay425_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤37) (j : Fin n) :
    Fin 37 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay425_supportThrough32 : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_supportThrough37 : ∀ j : Fin 5,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 5,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_support_checked : ∀ j,((localReplay425_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay425_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay425_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h37 : j.val<37
  · let offset : Fin 5 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay425_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay425_supportThrough37 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay425_tree_checked : localReplay425_tree.check localReplay425_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed341Ordinary61d20To153d50ProjectionSupport16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay425_model.core.parameters p X localReplay425_model.core.orders localReplay425_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay425_model.core.signs i (localReplay425_model.core.orders i 0))
    (bank : ∀ j,(localReplay425_model.bank j).eval (chartPoint p X)≤(localReplay425_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay425_model.core.orders localReplay425_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay425_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,localReplay425_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay425_model,asRow,Row.eval]
    simp
  exact localReplay425_tree.sound ⟨hCore,localReplay425_cap_checked,bank⟩ ranges localReplay425_tree_checked

theorem exclude300Mixed341Ordinary61d20To153d50Projection {p : ℝ} (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (341:Fin 409)).1 (representativePattern (341:Fin 409)).2) : False := by
  rw [show representativePattern (341:Fin 409)=(localReplay425_model.core.orders,localReplay425_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(61/20 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary61d20To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(10899/15625 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(821631/1000000 : ℝ)=(2464893/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay425_model.core.parameters.k:ℝ) (localReplay425_model.core.parameters.A:ℝ)
      (localReplay425_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs := by
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay425_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay425_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay425_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)+(localReplay425_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(61/20 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(153/50 : ℝ))≤(((419015420007/400000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(153/50 : ℝ)=(35050/829107 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(419015420007/400000000000:ℚ)) (p:=(35050/829107:ℚ)) ⟨3, 2, 1⟩ ⟨419015420007, 400000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay425_model.core.signs i (localReplay425_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed341Ordinary61d20To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (419015420007/400000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(153/50 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (419015420007/400000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase341

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase355

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase355

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase361

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase361
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay426_anchorFacts :
    (111379/100000 : ℝ)<cyclicRatio (153/50 : ℝ) (10729/12500 : ℝ) ∧
    scalarEnvelope (153/50 : ℝ) (204449/250000 : ℝ)<cyclicRatio (153/50 : ℝ) (10729/12500 : ℝ) ∧
    (698357/1000000 : ℝ)*(3:ℝ)^(1/(153/50 : ℝ))≤1 := by
  let v0 : ℝ := (153/50 : ℝ)
  have h0 : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153/50:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (10729/12500 : ℝ)
  have h8 : (⟨(10729/12500:ℚ), (10729/12500:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10729/12500:ℚ)
  let v10 : ℝ := (1771/12500 : ℝ)
  have h10 : (⟨(1771/12500:ℚ), (1771/12500:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1771/12500:ℚ)
  let v12 : ℝ := (14271/12500 : ℝ)
  have h12 : (⟨(14271/12500:ℚ), (14271/12500:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14271/12500:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (204449/250000 : ℝ)
  have h16 : (⟨(204449/250000:ℚ), (204449/250000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (204449/250000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(3132828746077/5000000000000:ℚ), (6265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10729/12500:ℚ) (6265657492154,6265657492157)) (right:=powerIntervalFromScaled (10729/12500:ℚ) (6265657492154,6265657492157)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(2529322209/1000000000000:ℚ), (25293222093/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1771/12500:ℚ) (25293222090,25293222093)) (right:=powerIntervalFromScaled (1771/12500:ℚ) (25293222090,25293222093)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(5403730046987/10000000000000:ℚ), (540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (204449/250000:ℚ) (5403730046987,5403730046990)) (right:=powerIntervalFromScaled (204449/250000:ℚ) (5403730046987,5403730046990)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(13132828746077/5000000000000:ℚ), (26265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(2529322209/500000000000:ℚ), (25293222093/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(20861961827867/2500000000000:ℚ), (83447847311477/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(15403730046987/10000000000000:ℚ), (1540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7701865023493/10000000000000:ℚ), (1540373004699/2000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13710553645793/10000000000000:ℚ), (3427638411449/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13132828746077/5000000000000:ℚ) (13710553645793,13710553645796)) (right:=powerIntervalFromScaled (26265657492157/10000000000000:ℚ) (13710553645793,13710553645796)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20003963713767/10000000000000:ℚ), (20003963713771/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20861961827867/2500000000000:ℚ) (20003963713767,20003963713770)) (right:=powerIntervalFromScaled (83447847311477/10000000000000:ℚ) (20003963713768,20003963713771)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9182053897031/10000000000000:ℚ), (1836410779407/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7701865023493/10000000000000:ℚ) (9182053897031,9182053897034)) (right:=powerIntervalFromScaled (1540373004699/2000000000000:ℚ) (9182053897032,9182053897035)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(7295096985343/5000000000000:ℚ), (14590193970693/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16348065602197/10000000000000:ℚ), (8174032801101/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(1362338800183/2500000000000:ℚ), (2724677600367/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3974569766847/10000000000000:ℚ), (79491395337/200000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5409806029307/10000000000000:ℚ), (2704903014657/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(163589220593/2000000000000:ℚ), (817946102969/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(120508604663/200000000000:ℚ), (6025430233153/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(2227595666277/2000000000000:ℚ), (5568989165703/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(45551/250000:ℚ), (45551/250000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(163589220593/1000000000000:ℚ), (817946102969/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(1392237209599/1250000000000:ℚ), (696118604803/625000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (2227595666277/2000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(696118604803/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7159653143701/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(10729/12500 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num] using ((by norm_num : (111379/100000 : ℝ)<(2227595666277/2000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (696118604803/625000000000 : ℝ)<(2227595666277/2000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(698357/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay426_rateCell0 (p : ℝ) (ha : (153/50 : ℝ)≤p) (hb : p≤(307/100 : ℝ)) :
    0<affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (10729/12500 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (10729/12500 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (10729/12500 : ℝ) := by
  have hpI : (⟨(153/50:ℚ), (307/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (10729/12500 : ℝ)
  have h6 : (⟨(10729/12500:ℚ), (10729/12500:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10729/12500:ℚ)
  let v8 : ℝ := (1771/12500 : ℝ)
  have h8 : (⟨(1771/12500:ℚ), (1771/12500:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1771/12500:ℚ)
  let v10 : ℝ := (14271/12500 : ℝ)
  have h10 : (⟨(14271/12500:ℚ), (14271/12500:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14271/12500:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/307:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (204449/250000 : ℝ)
  have h14 : (⟨(204449/250000:ℚ), (204449/250000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (204449/250000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (50/153 : ℝ)
  have h18 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50/153:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (50/46971:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(204449/250000:ℚ), (204449/250000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3128046118271/5000000000000:ℚ), (6265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10729/12500:ℚ) (6256092236542,6265657492157)) (right:=powerIntervalFromScaled (10729/12500:ℚ) (6256092236542,6265657492157)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(12401872073/5000000000000:ℚ), (25293222093/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1771/12500:ℚ) (24803744146,25293222093)) (right:=powerIntervalFromScaled (1771/12500:ℚ) (24803744146,25293222093)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(10424657608411/1250000000000:ℚ), (83977334689847/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83977334689847)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83977334689847)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5392871780669/10000000000000:ℚ), (540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (204449/250000:ℚ) (5392871780669,5403730046990)) (right:=powerIntervalFromScaled (204449/250000:ℚ) (5392871780669,5403730046990)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13128046118271/5000000000000:ℚ), (26265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(12401872073/2500000000000:ℚ), (25293222093/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(4172343417779/500000000000:ℚ), (84027921134033/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15392871780669/10000000000000:ℚ), (1540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(3848217945167/5000000000000:ℚ), (1540373004699/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13694842198259/10000000000000:ℚ), (3427638411449/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13128046118271/5000000000000:ℚ) (13694842198259,13708921739893)) (right:=powerIntervalFromScaled (26265657492157/10000000000000:ℚ) (13696467117628,13710553645796)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(798350415723/400000000000:ℚ), (5012325088343/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4172343417779/500000000000:ℚ) (19958760393075,20003887022782)) (right:=powerIntervalFromScaled (84027921134033/10000000000000:ℚ) (20003923516734,20049300353372)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(4589969093667/5000000000000:ℚ), (4592303254581/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3848217945167/5000000000000:ℚ) (9179938187334,9182497103983)) (right:=powerIntervalFromScaled (1540373004699/2000000000000:ℚ) (9182053897032,9184606509162)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14557224243963/10000000000000:ℚ), (3660009378553/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(2860514049447/2000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14302570247235,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14302570247235,14319306287402)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(16328958399863/10000000000000:ℚ), (8174032801101/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5442986133287/10000000000000:ℚ), (2724677600367/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(1984962195511/5000000000000:ℚ), (3979129603573/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(1339990621447/2500000000000:ℚ), (5442775756037/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(407696745419/5000000000000:ℚ), (410030906333/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-1527782886537/10000000000000:ℚ), (-190972860817/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨10729, 6250, -1⟩ ⟨10729, 6250, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-478628214471/5000000000000:ℚ), (-955795065557/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-734694309213/2500000000000:ℚ), (-731183225151/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1119274418439/10000000000000:ℚ), (-556759887217/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(386125181727/400000000000:ℚ), (9656771941143/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13128046118271, 10000000000000, 1⟩ ⟨26265657492157, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-5388023179791/5000000000000:ℚ), (-10766649317609/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4885460713769/2500000000000:ℚ), (-781673714203/400000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3542, 3125, -3⟩ ⟨3542, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-6178452143/1250000000000:ℚ), (-48471087031/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-6178452143/625000000000:ℚ), (-48471087031/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(57806576236579/10000000000000:ℚ), (58208652771211/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(57707721002291/10000000000000:ℚ), (58111710597149/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(17658562626701/1000000000000:ℚ), (2787546117707/156250000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(4203022611623/2000000000000:ℚ), (21379226692253/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(10608125146073/5000000000000:ℚ), (21285640450713/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨4172343417779, 4000000000000, 3⟩ ⟨84027921134033, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-135263696299/5000000000000:ℚ), (162976400107/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(210076527099/10000000000000:ℚ), (219473569073/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(83398792891/10000000000000:ℚ), (87331377591/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(357611521/80000000000:ℚ), (4753251047/1000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6020870396427/10000000000000:ℚ), (3015037804489/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(4382358025231/5000000000000:ℚ), (4414026656449/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10496121925011/10000000000000:ℚ), (10939022759689/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(73596422643/80000000000:ℚ), (4828513805677/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(18488508541/20000000000:ℚ), (303267503807/312500000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(574583956981/2000000000000:ℚ), (2962380793051/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15602744745349/5000000000000:ℚ), (33779432940711/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-40228472447/200000000000:ℚ), (-2011423622349/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨204449, 125000, -1⟩ ⟨204449, 125000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-271729756633/2500000000000:ℚ), (-1084734969193/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-1668420705727/5000000000000:ℚ), (-331928900573/1000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(103/50:ℚ), (207/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6594397356639/10000000000000:ℚ), (6607674832097/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (204449/250000:ℚ) (6594397356639,6607674832097)) (right:=powerIntervalFromScaled (204449/250000:ℚ) (6594397356639,6607674832097)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-1668420705727/5000000000000:ℚ), (-331928900573/1000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(3848217945167/2500000000000:ℚ), (1540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2167783542279/10000000000000:ℚ), (-269357567583/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2618277426777/10000000000000:ℚ), (-163201614137/625000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨3848217945167, 2500000000000, -1⟩ ⟨1540373004699, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(443442283913/10000000000000:ℚ), (463416886113/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(45551/250000:ℚ), (45551/250000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(334524291497/2000000000000:ℚ), (418368011099/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(37085553961/5000000000000:ℚ), (38775760191/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(37085553961/5000000000000:ℚ), (38775760191/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(6648665449/1000000000000:ℚ), (3362506883/500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(6648665449/500000000000:ℚ), (3362506883/250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1102913845277/2000000000000:ℚ), (2916055897867/5000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (204449/250000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(3660009378553/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4592303254581/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15602744745349/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(2916055897867/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(204449/250000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (3660009378553/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4592303254581/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15602744745349/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (2916055897867/5000000000000 : ℝ)≤(15602744745349/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary153d50To307d100 (p : ℝ) (ha : (153/50 : ℝ)≤p) (hb : p≤(307/100 : ℝ)) :
    1<affineFrameK (153/50 : ℝ) (111379/100000 : ℝ) (0 : ℝ) p ∧ affineFrameK (153/50 : ℝ) (111379/100000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (698357/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (153/50 : ℝ) (307/100 : ℝ),
      0<affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (10729/12500 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (10729/12500 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (10729/12500 : ℝ) := by
    intro x hx
    exact localReplay426_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay426_anchorFacts.1 localReplay426_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(153/50 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(698357/1000000 : ℝ))).trans localReplay426_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP307D100N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10232605347526, 10232605347529), (10466945952484, 10466945952487), (10703008173521, 10703008173524),
  (10940778679286, 10940778679289), (11180244436910, 11180244436913), (11421392701080, 11421392701083), (11664211003662, 11664211003665),
  (11908687143839, 11908687143842), (12154809178737, 12154809178740), (12402565414495, 12402565414498), (12651944397772, 12651944397775),
  (12902934907646, 12902934907649), (13155525947891, 13155525947894), (13409706739609, 13409706739612), (13665466714196, 13665466714199),
  (13922795506618, 13922795506621), (14181682948987, 14181682948990), (14442119064417, 14442119064420), (14704094061144, 14704094061147),
  (14967598326894, 14967598326897), (15232622423489, 15232622423492), (15499157081676, 15499157081679), (15767193196172, 15767193196175),
  (16036721820901, 16036721820904), (16307734164434, 16307734164437), (16580221585599, 16580221585602), (16854175589267, 16854175589270),
  (17129587822305, 17129587822308), (17406450069678, 17406450069681), (17684754250702, 17684754250705), (17964492415438, 17964492415441),
  (18245656741217, 18245656741220), (18528239529296, 18528239529299), (18812233201637, 18812233201640), (19097630297792, 19097630297795),
  (19384423471913, 19384423471916), (19672605489855, 19672605489858), (19962169226390, 19962169226393), (20253107662511, 20253107662514),
  (20545413882828, 20545413882831), (20839081073057, 20839081073060), (21134102517591, 21134102517594), (21430471597148, 21430471597151),
  (21728181786506, 21728181786509), (22027226652299, 22027226652302), (22327599850895, 22327599850898), (22629295126339, 22629295126342),
  (22932306308357, 22932306308360), (23236627310429, 23236627310432), (23542252127920, 23542252127923), (23849174836264, 23849174836267),
  (24157389589214, 24157389589217), (24466890617132, 24466890617135), (24777672225345, 24777672225348), (25089728792536, 25089728792539),
  (25403054769193, 25403054769196), (25717644676100, 25717644676103), (26033493102867, 26033493102870), (26350594706516, 26350594706519),
  (26668944210090, 26668944210093), (26988536401316, 26988536401319), (27309366131295, 27309366131298), (27631428313240, 27631428313243),
  (27954717921237, 27954717921240)
]

def supportGrid310SharedP307D100N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP307D100N64[i.val]!⟩

theorem supportGridValid310SharedP307D100N64 : supportGrid310SharedP307D100N64.Valid (307/207:ℚ) (307/207:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase341

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[569273783676717065934051311990417825456083885619994204158869895744240269299060994382525134309328009287808980689373781286139876180372072227722863631420353072932717128869802181028113056766599462433459578286509820208807439789772065278646582404162600489804166217883245069951452884694372132614372845877608526316831536746182800360535001878174814336944920888315993206466094073557748712213041320373233271926946532235225659,
  1011584124199521824263856427590524827068519378647353811518670591467028466208747085237285721765083060996203883037043627728071712158431931811453870400301763967750225048704310757658760680334185223166167152707596348891975828657159789280870617381467846007813073665487021206806266489696107762738190578684823545993535300945957180830601547164288901087696509842445370147399353349377167227290361624905948768777151856375316702,
  4688820498973358580581136416186174407854137837276544195534772831983803679544593387977237064716805252818876536572049205889742608704955356200533354225303682078444998891746695815845852007100703306128527141418840742399066183921679237818386539625015745307817277513]

private def localReplay428_model : ClippedChartReplay 64 42 10 1 where
  core := ⟨⟨(111379/100000:ℚ),(613347/250000:ℚ),(698357/1000000:ℚ),(317782558321/1250000000000:ℚ),(888522910417/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP307D100N64 (by decide) (307/207:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(73545159393/312500000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2145551285221/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(60234620231/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(2055442521387/5000000000000:ℚ),(153610733991/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(202550855451/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay428_tree : ClippedChartTree 42 10 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3196871139281360620833315939000085697459914745680540869337888145338743589986570455678766340001939115538217954237482083737205200282997698900287704037685503313335601211272376145233027236422008910971110378228737970006108667021857306892110427175223552 (-115064103313076756439/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3107066034383089363308350311412850098409667806943852811779298283704367777301750999968065587805443987072475048232806584005843870443240564377831607579784762467385068408752983387629098476419706866685377727730135981206330719047937101317072219687411840 (-447327091084141299/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2956636071575153828078348169276602201950582737507269242951682672558500690310171797622891394279457849945955427514131344594024245554540843814045693041192947321818167520644567651946765872021738406211937965398039693866008271383019334721597382243647616 (-1702678194770706009/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3002426759266965453378062459445309597843457211519335388500512507824495920362781921715678004337219039231803324200832971422192857756113385911152583004757521337544625306628737762528969629365406109745278586208007072794939273476717392613085222195449984 (-1729048301246661843/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3181145017945384211411295445917467613087998233551200486809877374156850387149397792920579188147004850549524957619776976569247095083731680590749311286949284487169829563500488750410231334011250315466695891695403127798052791538862543834683602221891846 (-1831969225533732681/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3024909897400341555121189689119159857339040875304798994439331775717546911269190673920417671439063017195256923068825955876485340303126441654443091908370040095594816047779921915497895535745494219509799175757377059667275221807464253192070696711495808 (-870997989678452307/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2993863570106990339392541733075815887217549141325968713067640763413202503000538885294665497556294000980368291676878583320431600746385625227071627693594375162782501128192920786401765894492573790624614355249232671558619033868224286272415541417713794 (-1724116906882284063/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2979984045971088397923371261712679148212158018007310221368140681211280797830566089564775447002194827940001988484926943858068030955461988969089931140526938307165330459844034089166703387808926197927764594484313992644869242351120800015011270013915264 (-429030978099487971/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3184828783356373770824940599223342409547482138646982202796911984753008421101606885728102842375088013470702700739946514044978969426397722634633244117812612021777219457284044933624569600308797470677496209231316529923795051481905083927450678624223496 (-1834090663005469911/500000000000000000:ℚ) true))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (153/50:ℚ) := by
  decide +kernel

private def localReplay428_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤42) (j : Fin n) :
    Fin 42 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay428_supportThrough32 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough42 : ∀ j : Fin 10,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  have packed : ∀ j : Fin 10,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_support_checked : ∀ j,((localReplay428_model.core.support j).witness).Valid supportGrid310SharedP307D100N64 (307/207:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay428_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay428_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h42 : j.val<42
  · let offset : Fin 10 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay428_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay428_supportThrough42 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed341Ordinary153d50To307d100ProjectionSupport16 (p : ℝ) (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(153/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay428_model.core p (153/50:ℚ) (307/100:ℚ) (307/207:ℚ) supportGrid310SharedP307D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP307D100N64,localReplay428_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay428_model,asRow,Row.eval]
    simp
  exact localReplay428_tree.sound ⟨hCore,localReplay428_cap_checked,bank⟩ ranges localReplay428_tree_checked

theorem exclude300Mixed341Ordinary153d50To307d100Projection {p : ℝ} (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (341:Fin 409)).1 (representativePattern (341:Fin 409)).2) : False := by
  rw [show representativePattern (341:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(153/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary153d50To307d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(698357/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(204449/250000 : ℝ)=(613347/250000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((111379/100000:ℚ):ℚ):ℝ) (((613347/250000:ℚ):ℚ):ℝ) (((698357/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((111379/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((613347/250000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((698357/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(1567782558321/1250000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)=(1567782558321/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(7159653143701/5000000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)+(((888522910417/5000000000000:ℚ):ℚ):ℝ)=(7159653143701/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (153/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1567782558321/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(153/50:ℚ)) ⟨1567782558321, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7159653143701/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(153/50:ℚ)) ⟨7159653143701, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(153/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(307/100 : ℝ))≤(((10487656032001/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(307/100 : ℝ)=(72100/1663633 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10487656032001/10000000000000:ℚ)) (p:=(72100/1663633:ℚ)) ⟨3, 2, 1⟩ ⟨10487656032001, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed341Ordinary153d50To307d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10487656032001/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(307/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10487656032001/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase341

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase355

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase355

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase361

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase361
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay429_anchorFacts :
    (4469/4000 : ℝ)<cyclicRatio (307/100 : ℝ) (21393/25000 : ℝ) ∧
    scalarEnvelope (307/100 : ℝ) (407011/500000 : ℝ)<cyclicRatio (307/100 : ℝ) (21393/25000 : ℝ) ∧
    (27967/40000 : ℝ)*(3:ℝ)^(1/(307/100 : ℝ))≤1 := by
  let v0 : ℝ := (307/100 : ℝ)
  have h0 : (⟨(307/100:ℚ), (307/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (307/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (21393/25000 : ℝ)
  have h8 : (⟨(21393/25000:ℚ), (21393/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21393/25000:ℚ)
  let v10 : ℝ := (3607/25000 : ℝ)
  have h10 : (⟨(3607/25000:ℚ), (3607/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3607/25000:ℚ)
  let v12 : ℝ := (28607/25000 : ℝ)
  have h12 : (⟨(28607/25000:ℚ), (28607/25000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28607/25000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/307:ℚ), (100/307:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (407011/500000 : ℝ)
  have h16 : (⟨(407011/500000:ℚ), (407011/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (407011/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6198095524471/10000000000000:ℚ), (3099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21393/25000:ℚ) (6198095524471,6198095524474)) (right:=powerIntervalFromScaled (21393/25000:ℚ) (6198095524471,6198095524474)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(26227858397/10000000000000:ℚ), (32784823/12500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3607/25000:ℚ) (26227858397,26227858400)) (right:=powerIntervalFromScaled (3607/25000:ℚ) (26227858397,26227858400)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(20994333672461/2500000000000:ℚ), (83977334689847/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83977334689844,83977334689847)) (right:=powerIntervalFromScaled (2:ℚ) (83977334689844,83977334689847)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(1329208059469/2500000000000:ℚ), (5316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407011/500000:ℚ) (5316832237876,5316832237879)) (right:=powerIntervalFromScaled (407011/500000:ℚ) (5316832237876,5316832237879)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26198095524471/10000000000000:ℚ), (13099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(26227858397/5000000000000:ℚ), (32784823/6250000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(42014895203319/5000000000000:ℚ), (84029790406647/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(3829208059469/2500000000000:ℚ), (15316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(3829208059469/5000000000000:ℚ), (382920805947/500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(342124532979/250000000000:ℚ), (13684981319163/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26198095524471/10000000000000:ℚ) (13684981319160,13684981319163)) (right:=powerIntervalFromScaled (13099047762237/5000000000000:ℚ) (13684981319160,13684981319163)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(5001017117047/2500000000000:ℚ), (20004068468191/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42014895203319/5000000000000:ℚ) (20004068468188,20004068468191)) (right:=powerIntervalFromScaled (84029790406647/10000000000000:ℚ) (20004068468188,20004068468191)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(916769692577/1000000000000:ℚ), (4583848462887/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3829208059469/5000000000000:ℚ) (9167696925770,9167696925773)) (right:=powerIntervalFromScaled (382920805947/500000000000:ℚ) (9167696925771,9167696925774)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(2923506872483/2000000000000:ℚ), (14617534362421/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(2860514049447/2000000000000:ℚ), (7151285123619/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14302570247235,14302570247238)) (right:=powerIntervalFromScaled (3:ℚ) (14302570247235,14302570247238)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(8183072541253/5000000000000:ℚ), (1636614508251/1000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(681922711771/1250000000000:ℚ), (545538169417/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(199320027077/500000000000:ℚ), (3986400541543/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5382465637579/10000000000000:ℚ), (1076493127517/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(416151537113/5000000000000:ℚ), (83230307423/1000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6013599458457/10000000000000:ℚ), (300679972923/500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(2234514760843/2000000000000:ℚ), (5586286902117/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(92989/500000:ℚ), (92989/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(416151537113/2500000000000:ℚ), (83230307423/500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(5586246337371/5000000000000:ℚ), (2793123168699/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (2234514760843/2000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2793123168699/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7151285123619/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(21393/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num] using ((by norm_num : (4469/4000 : ℝ)<(2234514760843/2000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2793123168699/2500000000000 : ℝ)<(2234514760843/2000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(27967/40000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay429_rateCell0 (p : ℝ) (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ)) :
    0<affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (21393/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (21393/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (21393/25000 : ℝ) := by
  have hpI : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (21393/25000 : ℝ)
  have h6 : (⟨(21393/25000:ℚ), (21393/25000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21393/25000:ℚ)
  let v8 : ℝ := (3607/25000 : ℝ)
  have h8 : (⟨(3607/25000:ℚ), (3607/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3607/25000:ℚ)
  let v10 : ℝ := (28607/25000 : ℝ)
  have h10 : (⟨(28607/25000:ℚ), (28607/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28607/25000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(25/77:ℚ), (100/307:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (407011/500000 : ℝ)
  have h14 : (⟨(407011/500000:ℚ), (407011/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (407011/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/307 : ℝ)
  have h18 : (⟨(100/307:ℚ), (100/307:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/307:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23639:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(407011/500000:ℚ), (407011/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3094222831991/5000000000000:ℚ), (3099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21393/25000:ℚ) (6188445663982,6198095524474)) (right:=powerIntervalFromScaled (21393/25000:ℚ) (6188445663982,6198095524474)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(25724970867/10000000000000:ℚ), (32784823/12500000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3607/25000:ℚ) (25724970867,26227858400)) (right:=powerIntervalFromScaled (3607/25000:ℚ) (25724970867,26227858400)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(20994333672461/2500000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83977334689844,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (83977334689844,84561443244912)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5305903152691/10000000000000:ℚ), (5316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407011/500000:ℚ) (5305903152691,5316832237879)) (right:=powerIntervalFromScaled (407011/500000:ℚ) (5305903152691,5316832237879)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13094222831991/5000000000000:ℚ), (13099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(25724970867/5000000000000:ℚ), (32784823/6250000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(42014392315789/5000000000000:ℚ), (5288368685107/625000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15305903152691/10000000000000:ℚ), (15316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(1530590315269/2000000000000:ℚ), (382920805947/500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(854338400653/625000000000:ℚ), (13684981319163/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13094222831991/5000000000000:ℚ) (13669414410448,13683339175739)) (right:=powerIntervalFromScaled (13099047762237/5000000000000:ℚ) (13671049556227,13684981319163)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19959009629047/10000000000000:ℚ), (20049256687283/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42014392315789/5000000000000:ℚ) (19959009629047,20003990476328)) (right:=powerIntervalFromScaled (5288368685107/625000000000:ℚ) (20004027251691,20049256687283)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(3580299079/3906250000:ℚ), (4585141930439/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1530590315269/2000000000000:ℚ) (9165565642240,9168158896845)) (right:=powerIntervalFromScaled (382920805947/500000000000:ℚ) (9167696925771,9170283860878)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14584608603811/10000000000000:ℚ), (3666809726677/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14285962253249/10000000000000:ℚ), (7151285123619/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14302570247238)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14302570247238)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(16347140887147/10000000000000:ℚ), (1636614508251/1000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(2724523481191/5000000000000:ℚ), (545538169417/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(1990885787601/5000000000000:ℚ), (3990940306851/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(1333190273323/2500000000000:ℚ), (5415391396189/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(414858069561/5000000000000:ℚ), (325950921/3906250000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-77906029577/500000000000:ℚ), (-1558120591539/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨21393, 12500, -1⟩ ⟨21393, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-482869013251/5000000000000:ℚ), (-964234461867/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-2974473121627/10000000000000:ℚ), (-2960199797931/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1135795976513/10000000000000:ℚ), (-1129929385579/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(96273321531/100000000000:ℚ), (4815508126127/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13094222831991, 10000000000000, 1⟩ ⟨13099047762237, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10766812228767/10000000000000:ℚ), (-10757261538679/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4839998557367/2500000000000:ℚ), (-19359994229467/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3607, 3125, -3⟩ ⟨3607, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-6347139841/1250000000000:ℚ), (-49803528753/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-6347139841/625000000000:ℚ), (-49803528753/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(18190203991/3125000000:ℚ), (3663345373081/625000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(3631693658359/625000000000:ℚ), (5851391891179/1000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(89194396249297/5000000000000:ℚ), (90111435124157/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(527067050117/250000000000:ℚ), (4289550801871/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(21285743213353/10000000000000:ℚ), (5338783626129/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨42014392315789, 40000000000000, 3⟩ ⟨5288368685107, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-68113124959/2500000000000:ℚ), (81005398001/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(109655328957/5000000000000:ℚ), (228861348003/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(43662247191/5000000000000:ℚ), (91337197843/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(46568066613/10000000000000:ℚ), (3091416721/625000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6009059693149/10000000000000:ℚ), (3009114212399/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8763978370151/10000000000000:ℚ), (4413539705083/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10484809038843/10000000000000:ℚ), (10928823024769/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4594431981579/5000000000000:ℚ), (9646958869929/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9235432029771/10000000000000:ℚ), (1939284307493/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(710958521953/2500000000000:ℚ), (183290399837/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(31491802209717/10000000000000:ℚ), (17048149150159/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1028839431589/5000000000000:ℚ), (-2057678863177/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨407011, 250000, -1⟩ ⟨407011, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-218806666299/2000000000000:ℚ), (-218356895347/2000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-673924532201/2000000000000:ℚ), (-418972292947/1250000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(130362647513/200000000000:ℚ), (1632889601841/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407011/500000:ℚ) (6518132375650,6531558407364)) (right:=powerIntervalFromScaled (407011/500000:ℚ) (6518132375650,6531558407364)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-673924532201/2000000000000:ℚ), (-418972292947/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(1530590315269/1000000000000:ℚ), (382920805947/250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2201518347131/10000000000000:ℚ), (-27353716907/125000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-534987385189/2000000000000:ℚ), (-2667799036063/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨1530590315269, 1000000000000, -1⟩ ⟨382920805947, 250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(116570172233/2500000000000:ℚ), (97327914677/2000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(92989/500000:ℚ), (92989/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(426148391753/2500000000000:ℚ), (1705471051879/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(79481906277/10000000000000:ℚ), (82994970511/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(79481906277/10000000000000:ℚ), (82994970511/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(68842887151/10000000000000:ℚ), (34814034871/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(68842887151/5000000000000:ℚ), (34814034871/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1426901294469/2500000000000:ℚ), (15069634269/25000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (407011/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(3666809726677/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4585141930439/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (31491802209717/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(15069634269/25000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(407011/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (3666809726677/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4585141930439/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(31491802209717/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (15069634269/25000000000 : ℝ)≤(31491802209717/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary307d100To77d25 (p : ℝ) (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ)) :
    1<affineFrameK (307/100 : ℝ) (4469/4000 : ℝ) (0 : ℝ) p ∧ affineFrameK (307/100 : ℝ) (4469/4000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (27967/40000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (307/100 : ℝ) (77/25 : ℝ),
      0<affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (21393/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (21393/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (21393/25000 : ℝ) := by
    intro x hx
    exact localReplay429_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay429_anchorFacts.1 localReplay429_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(307/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(27967/40000 : ℝ))).trans localReplay429_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP77D25N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10232236884674, 10232236884677), (10466197917881, 10466197917884), (10701869484937, 10701869484940),
  (10939238281024, 10939238281027), (11178291299661, 11178291299664), (11419015821777, 11419015821780), (11661399405325, 11661399405328),
  (11905429875426, 11905429875429), (12151095314977, 12151095314980), (12398384055734, 12398384055737), (12647284669808, 12647284669811),
  (12897785961562, 12897785961565), (13149876959892, 13149876959895), (13403546910850, 13403546910853), (13658785270616, 13658785270619),
  (13915581698771, 13915581698774), (14173926051870, 14173926051873), (14433808377302, 14433808377305), (14695218907406, 14695218907409),
  (14958148053841, 14958148053844), (15222586402193, 15222586402196), (15488524706804, 15488524706807), (15755953885814, 15755953885817),
  (16024865016404, 16024865016407), (16295249330233, 16295249330236), (16567098209049, 16567098209052), (16840403180480, 16840403180483),
  (17115155913981, 17115155913984), (17391348216942, 17391348216945), (17668972030942, 17668972030945), (17948019428140, 17948019428143),
  (18228482607807, 18228482607810), (18510353892980, 18510353892983), (18793625727238, 18793625727241), (19078290671598, 19078290671601),
  (19364341401519, 19364341401522), (19651770704007, 19651770704010), (19940571474834, 19940571474837), (20230736715837, 20230736715840),
  (20522259532323, 20522259532326), (20815133130556, 20815133130559), (21109350815325, 21109350815328), (21404905987602, 21404905987605),
  (21701792142269, 21701792142272), (22000002865925, 22000002865928), (22299531834757, 22299531834760), (22600372812490, 22600372812493),
  (22902519648389, 22902519648392), (23205966275336, 23205966275339), (23510706707959, 23510706707962), (23816735040823, 23816735040826),
  (24124045446675, 24124045446678), (24432632174739, 24432632174742), (24742489549073, 24742489549076), (25053611966959, 25053611966962),
  (25365993897360, 25365993897363), (25679629879400, 25679629879403), (25994514520913, 25994514520916), (26310642497010, 26310642497013),
  (26628008548706, 26628008548709), (26946607481576, 26946607481579), (27266434164448, 27266434164451), (27587483528143, 27587483528146),
  (27909750564236, 27909750564239)
]

def supportGrid310SharedP77D25N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP77D25N64[i.val]!⟩

theorem supportGridValid310SharedP77D25N64 : supportGrid310SharedP77D25N64.Valid (77/52:ℚ) (77/52:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase341

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay431_supportWords : Array ℕ := #[524555815079207129922828006955127491006814452240515616997189742359462289540687706569461872218901202308853655732463021933817223738118692157481063609273725486278177927552549687838009934861670382521349841607723317115646442516158550277618409049910175829995809663698669156873761487454049501671202900313125984753729544849762719345052251629821648927607376838262382839798773046291815835437619268700874098531950532579255127,
  937846266569632354591172607630863386673083088730364185321958077716300500795903417532661410234079140758927489973811972231301390536961629888275262982888941558472470875631516889405700391720512775679365111953644011017000963721719591038216263852567769975251919970671946556310077843384972206436740744237212744629343231449657489620554598484438120494657817966967582864777355324006771480730978383355861399586178682095406389,
  782108626298681593018728628687976636522989976947231083034630230639454181929177079135908497862750925387927157346573027382337818967249315384269249277540730794036486301651768626682979588987956528065657410056705]

private def localReplay431_model : ClippedChartReplay 64 40 11 1 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) localReplay431_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10720632010019/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(5958582189/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64085028191/156250000000:ℚ),(-665044446047/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(64085028191/156250000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(3234575396031/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay431_tree : ClippedChartTree 40 11 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3214443545254234880073684190267919371405951155209224695141104752288782260104366149030559920881681432965059289503670952003177538587550525426247348646973505234305459462191097188548191397037965651067421789408881454314824156124694436479807618945237248 (-18511453425911531187/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3122969743697204250083818370068690230967002115339986559146967210957666903741758259426367233565850123945700365901554070958912587272542599295386795315966628590592411728515792823196825230219721668483840599963664653245821215900719386299501813858230400 (-17984670354509997/5000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2970235643292600586761330668055655272866818164399139290250619319159924319318965284980162438285610893206700711656748959367959398883032708669868988852457508557760378739431714681254397820328532735658392109932127736582313348974066472841910610806710400 (-68420398868625387/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3015041001617297264030401443157059817001859820351558014642161243006719790123003277583723090057067470724418228699340898764364703228772023785915784079500165714376815587823522227627675610287111421731209948117404070509707030833097172860972415574683776 (-1736312654101377/500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3203635683641928929485310386204522925368051502712239107826780857677787440466746018411445769487422937133243801980341215792643721669713322177941375407940629366550275904518695032825672919472710514208129041937853845411519809660837360318475124076839174 (-115307575285518428589/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3042461570015838984083729771708259355948066788831080383788708207100899226715267112124878472997944457220606246451305397100624369884935299245038624002605977349313045879708504559579982467866990816228822462419683647817521523898636642517300801273589888 (-70084148750186349/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3003651095276408972068580328861577437341990153680385400273956446774232487166242222626360369121165426879261250908268936201769430852835514144030342144529088304545909388262486220607668189069737049229699692225666892264335220658910855897844644834447490 (-69190135647422487/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2993942336027479003599655599864746296706022450340058163378337430431684055708151433235202934149294056273783191000753266905940660417478224848129227830688241030034853725138758777569196167148994805610804701382604924229620221738884917987650198524481664 (-8620811298979179/2500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3200453425847699839814010041868335319991268540637166265773210661426119297637721520402930602739179658904497573885902806156912389582690472948712085027981777246597368112258481963308704364368378997117533574335526236311594338320460474250761599104876809 (-73723543986289119/20000000000000000:ℚ) true))

private theorem localReplay431_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay431_model.capPower j) (localReplay431_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def localReplay431_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤40) (j : Fin n) :
    Fin 40 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay431_supportThrough32 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough40 : ∀ j : Fin 8,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 8,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_support_checked : ∀ j,((localReplay431_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay431_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay431_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h40 : j.val<40
  · let offset : Fin 8 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay431_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay431_supportThrough40 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay431_tree_checked : localReplay431_tree.check localReplay431_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed341Ordinary307d100To77d25ProjectionSupport16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay431_model.core.parameters p X localReplay431_model.core.orders localReplay431_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay431_model.core.signs i (localReplay431_model.core.orders i 0))
    (bank : ∀ j,(localReplay431_model.bank j).eval (chartPoint p X)≤(localReplay431_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay431_model.core.orders localReplay431_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay431_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,localReplay431_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay431_model,asRow,Row.eval]
    simp
  exact localReplay431_tree.sound ⟨hCore,localReplay431_cap_checked,bank⟩ ranges localReplay431_tree_checked

theorem exclude300Mixed341Ordinary307d100To77d25Projection {p : ℝ} (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (341:Fin 409)).1 (representativePattern (341:Fin 409)).2) : False := by
  rw [show representativePattern (341:Fin 409)=(localReplay431_model.core.orders,localReplay431_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(307/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary307d100To77d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(27967/40000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(407011/500000 : ℝ)=(1221033/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay431_model.core.parameters.k:ℝ) (localReplay431_model.core.parameters.A:ℝ)
      (localReplay431_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs := by
    change OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ) (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay431_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay431_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay431_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)+(localReplay431_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(307/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(77/25 : ℝ))≤(((10499835488609/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(77/25 : ℝ)=(18525/417263 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10499835488609/10000000000000:ℚ)) (p:=(18525/417263:ℚ)) ⟨3, 2, 1⟩ ⟨10499835488609, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay431_model.core.signs i (localReplay431_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed341Ordinary307d100To77d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10499835488609/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(77/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10499835488609/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase341

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase355

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase355

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase361

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase361
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (61/20:ℝ) ≤ p) (hb : p ≤ (123/40:ℝ)) (j : Fin 1)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![341] : Fin 1 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (153/50 : ℝ) with hi0 | lo0
    · exact ProjectionCase341.exclude300Mixed341Ordinary61d20To153d50Projection ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (307/100 : ℝ) with hi1 | lo1
    · exact ProjectionCase341.exclude300Mixed341Ordinary153d50To307d100Projection lo0.le hi1 ordinary P state.negative chart
    exact ProjectionCase341.exclude300Mixed341Ordinary307d100To77d25Projection lo1.le (by linarith only [hb]) ordinary P state.negative chart

#print axioms solution
