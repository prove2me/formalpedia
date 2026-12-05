-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_342_353_360_363_365_367_372_373_77d25_31d10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T03:04:37.671621+00:00
-- url     : https://prove2.me/submissions/1a59d3c4-1363-4d16-8093-0f6998ac8734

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
    (14009/12500 : ℝ)<cyclicRatio (77/25 : ℝ) (85317/100000 : ℝ) ∧
    scalarEnvelope (77/25 : ℝ) (405153/500000 : ℝ)<cyclicRatio (77/25 : ℝ) (85317/100000 : ℝ) ∧
    (699987/1000000 : ℝ)*(3:ℝ)^(1/(77/25 : ℝ))≤1 := by
  let v0 : ℝ := (77/25 : ℝ)
  have h0 : (⟨(77/25:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77/25:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (85317/100000 : ℝ)
  have h8 : (⟨(85317/100000:ℚ), (85317/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85317/100000:ℚ)
  let v10 : ℝ := (14683/100000 : ℝ)
  have h10 : (⟨(14683/100000:ℚ), (14683/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14683/100000:ℚ)
  let v12 : ℝ := (114683/100000 : ℝ)
  have h12 : (⟨(114683/100000:ℚ), (114683/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114683/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(25/77:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (405153/500000 : ℝ)
  have h16 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (405153/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6131822489527/10000000000000:ℚ), (613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85317/100000:ℚ) (6131822489527,6131822489530)) (right:=powerIntervalFromScaled (85317/100000:ℚ) (6131822489527,6131822489530)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(27151234473/10000000000000:ℚ), (6787808619/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14683/100000:ℚ) (27151234473,27151234476)) (right:=powerIntervalFromScaled (14683/100000:ℚ) (27151234473,27151234476)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(84561443244909/10000000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84561443244909,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (84561443244909,84561443244912)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2615827449661/5000000000000:ℚ), (209266195973/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (5231654899322,5231654899325)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (5231654899322,5231654899325)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26131822489527/10000000000000:ℚ), (2613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(27151234473/5000000000000:ℚ), (6787808619/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(16923149142771/2000000000000:ℚ), (10576968214233/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7615827449661/5000000000000:ℚ), (609266195973/400000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7615827449661/10000000000000:ℚ), (7615827449663/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13659811541129/10000000000000:ℚ), (3414952885283/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26131822489527/10000000000000:ℚ) (13659811541129,13659811541132)) (right:=powerIntervalFromScaled (2613182248953/1000000000000:ℚ) (13659811541129,13659811541132)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20004169004093/10000000000000:ℚ), (312565140689/156250000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16923149142771/2000000000000:ℚ) (20004169004093,20004169004096)) (right:=powerIntervalFromScaled (10576968214233/1250000000000:ℚ) (20004169004093,20004169004096)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4576847731527/5000000000000:ℚ), (9153695463057/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7615827449661/10000000000000:ℚ) (9153695463054,9153695463057)) (right:=powerIntervalFromScaled (7615827449663/10000000000000:ℚ) (9153695463054,9153695463057)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(2928908490993/2000000000000:ℚ), (14644542454971/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14285962253249/10000000000000:ℚ), (3571490563313/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14285962253252)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14285962253252)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16383570090893/10000000000000:ℚ), (16383570090897/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5461190030297/10000000000000:ℚ), (5461190030299/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(999499519787/2500000000000:ℚ), (3997998079151/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5355457545029/10000000000000:ℚ), (1071091509007/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(846304536943/10000000000000:ℚ), (423152268473/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6002001920849/10000000000000:ℚ), (1500500480213/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(11207262629527/10000000000000:ℚ), (5603631314773/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(94847/500000:ℚ), (94847/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(846304536943/5000000000000:ℚ), (423152268473/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(2801798757403/2500000000000:ℚ), (11207195029653/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (11207262629527/10000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(11207195029653/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(3571490563313/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(85317/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num] using ((by norm_num : (14009/12500 : ℝ)<(11207262629527/10000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (11207195029653/10000000000000 : ℝ)<(11207262629527/10000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(699987/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay88_rateCell0 (p : ℝ) (ha : (77/25 : ℝ)≤p) (hb : p≤(309/100 : ℝ)) :
    0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (85317/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (85317/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (85317/100000 : ℝ) := by
  have hpI : (⟨(77/25:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (85317/100000 : ℝ)
  have h6 : (⟨(85317/100000:ℚ), (85317/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85317/100000:ℚ)
  let v8 : ℝ := (14683/100000 : ℝ)
  have h8 : (⟨(14683/100000:ℚ), (14683/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14683/100000:ℚ)
  let v10 : ℝ := (114683/100000 : ℝ)
  have h10 : (⟨(114683/100000:ℚ), (114683/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114683/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/309:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (405153/500000 : ℝ)
  have h14 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (405153/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (25/77 : ℝ)
  have h18 : (⟨(25/77:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25/77:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23793:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(612209309981/1000000000000:ℚ), (613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85317/100000:ℚ) (6122093099810,6131822489530)) (right:=powerIntervalFromScaled (85317/100000:ℚ) (6122093099810,6131822489530)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(3329413539/1250000000000:ℚ), (6787808619/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14683/100000:ℚ) (26635308312,27151234476)) (right:=powerIntervalFromScaled (14683/100000:ℚ) (26635308312,27151234476)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(84561443244909/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84561443244909,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (84561443244909,85149614596270)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5220662027899/10000000000000:ℚ), (209266195973/400000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (5220662027899,5231654899325)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (5220662027899,5231654899325)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(2612209309981/1000000000000:ℚ), (2613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(3329413539/625000000000:ℚ), (6787808619/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(84614713861533/10000000000000:ℚ), (42601958532611/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15220662027899/10000000000000:ℚ), (609266195973/400000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7610331013949/10000000000000:ℚ), (7615827449663/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6822193619641/5000000000000:ℚ), (3414952885283/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2612209309981/1000000000000:ℚ) (13644387239282,13658160094673)) (right:=powerIntervalFromScaled (2613182248953/1000000000000:ℚ) (13646031681008,13659811541132)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19959253816973/10000000000000:ℚ), (20049209782529/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84614713861533/10000000000000:ℚ) (19959253816973,20004089801768)) (right:=powerIntervalFromScaled (42601958532611/5000000000000:ℚ) (20004126812747,20049209782529)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1143943753319/1250000000000:ℚ), (4578157688647/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7610331013949/10000000000000:ℚ) (9151550026552,9154176271075)) (right:=powerIntervalFromScaled (7615827449663/10000000000000:ℚ) (9153695463054,9156315377294)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7305830595419/5000000000000:ℚ), (7347053931747/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(1783685106577/1250000000000:ℚ), (3571490563313/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14285962253252)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14285962253252)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(3272933745241/2000000000000:ℚ), (16383570090897/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5454889575401/10000000000000:ℚ), (5461190030299/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3993385676643/10000000000000:ℚ), (4002517617337/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2652946068253/5000000000000:ℚ), (2694169404581/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(421842311353/5000000000000:ℚ), (106056246681/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-99247784217/625000000000:ℚ), (-1587964547471/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨85317, 50000, -1⟩ ⟨85317, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-973711672477/10000000000000:ℚ), (-972166679881/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-1504384533977/5000000000000:ℚ), (-2994273374033/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-575905050269/5000000000000:ℚ), (-114583411671/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(2400490855483/2500000000000:ℚ), (1200710913903/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨2612209309981, 2000000000000, 1⟩ ⟨2613182248953, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-5378748705881/5000000000000:ℚ), (-5373898769321/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-19184798240073/10000000000000:ℚ), (-2398099780009/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨14683, 12500, -3⟩ ⟨14683, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-2604454777/500000000000:ℚ), (-25549650801/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-2604454777/250000000000:ℚ), (-25549650801/2500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(14653381492321/2500000000000:ℚ), (7377651910397/1250000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(14627336944551/2500000000000:ℚ), (14729754169993/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(45052197789217/2500000000000:ℚ), (91029880770557/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10575147092059/5000000000000:ℚ), (21516324198537/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(5338807703021/2500000000000:ℚ), (5356155786821/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨84614713861533, 80000000000000, 3⟩ ⟨42601958532611, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-137164481583/5000000000000:ℚ), (161093386453/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(228625474919/10000000000000:ℚ), (5958133701/250000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(18259793937/2000000000000:ℚ), (95390140419/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(12110562133/2500000000000:ℚ), (12849859891/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(5997482382663/10000000000000:ℚ), (6006614323357/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8763318057349/10000000000000:ℚ), (4413091938091/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(2618367143869/2500000000000:ℚ), (2183718159643/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4589116814527/5000000000000:ℚ), (1204618625673/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(4613337938793/5000000000000:ℚ), (2422087111237/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2815249136423/10000000000000:ℚ), (2903419512233/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15889326083797/5000000000000:ℚ), (1376552905333/400000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-105171662439/500000000000:ℚ), (-2103433248779/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨405153, 250000, -1⟩ ⟨405153, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1100443686139/10000000000000:ℚ), (-274532852253/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-340037099017/1000000000000:ℚ), (-845561184939/2500000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(52/25:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1610706951417/2500000000000:ℚ), (6456394126817/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (6442827805668,6456394126817)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (6442827805668,6456394126817)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-340037099017/1000000000000:ℚ), (-845561184939/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7610331013949/5000000000000:ℚ), (7615827449663/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-446809867263/2000000000000:ℚ), (-2220536614117/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2730784248327/10000000000000:ℚ), (-1361782260279/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7610331013949, 5000000000000, -1⟩ ⟨7615827449663, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(489515184243/10000000000000:ℚ), (51024763421/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(94847/500000:ℚ), (94847/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(108499633171/625000000000:ℚ), (1736898089181/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(3399181947/400000000000:ℚ), (88624814087/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(3399181947/400000000000:ℚ), (88624814087/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(71180374259/10000000000000:ℚ), (14397347149/2000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(71180374259/5000000000000:ℚ), (14397347149/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(59024449293/100000000000:ℚ), (622536865039/1000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (405153/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7347053931747/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4578157688647/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15889326083797/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(622536865039/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(405153/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7347053931747/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4578157688647/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15889326083797/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (622536865039/1000000000000 : ℝ)≤(15889326083797/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary77d25To309d100 (p : ℝ) (ha : (77/25 : ℝ)≤p) (hb : p≤(309/100 : ℝ)) :
    1<affineFrameK (77/25 : ℝ) (14009/12500 : ℝ) (0 : ℝ) p ∧ affineFrameK (77/25 : ℝ) (14009/12500 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (699987/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (77/25 : ℝ) (309/100 : ℝ),
      0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (85317/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (85317/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (85317/100000 : ℝ) := by
    intro x hx
    exact localReplay88_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay88_anchorFacts.1 localReplay88_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(77/25 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(699987/1000000 : ℝ))).trans localReplay88_anchorFacts.2.2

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

def gridExponents310SharedP309D100N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231871960860, 10231871960863), (10465457094198, 10465457094201), (10700741812306, 10700741812309),
  (10937712837191, 10937712837194), (11176357189043, 11176357189046), (11416662175299, 11416662175302), (11658615380261, 11658615380264),
  (11902204655227, 11902204655230), (12147418109107, 12147418109110), (12394244099496, 12394244099499), (12642671224173, 12642671224176),
  (12892688312992, 12892688312995), (13144284420167, 13144284420170), (13397448816893, 13397448816896), (13652170984311, 13652170984314),
  (13908440606789, 13908440606792), (14166247565492, 14166247565495), (14425581932241, 14425581932244), (14686433963630, 14686433963633),
  (14948794095394, 14948794095397), (15212652937021, 15212652937024), (15478001266578, 15478001266581), (15744830025754, 15744830025757),
  (16013130315108, 16013130315111), (16282893389500, 16282893389503), (16554110653709, 16554110653712), (16826773658220, 16826773658223),
  (17100874095177, 17100874095180), (17376403794489, 17376403794492), (17653354720086, 17653354720089), (17931718966312, 17931718966315),
  (18211488754457, 18211488754460), (18492656429414, 18492656429417), (18775214456454, 18775214456457), (19059155418126, 19059155418129),
  (19344472011260, 19344472011263), (19631157044076, 19631157044079), (19919203433402, 19919203433405), (20208604201977, 20208604201980),
  (20499352475855, 20499352475858), (20791441481893, 20791441481896), (21084864545325, 21084864545328), (21379615087415, 21379615087418),
  (21675686623194, 21675686623197), (21973072759257, 21973072759260), (22271767191648, 22271767191651), (22571763703800, 22571763703803),
  (22873056164549, 22873056164552), (23175638526204, 23175638526207), (23479504822681, 23479504822684), (23784649167697, 23784649167700),
  (24091065753011, 24091065753014), (24398748846729, 24398748846732), (24707692791653, 24707692791656), (25017892003683, 25017892003686),
  (25329340970260, 25329340970263), (25642034248867, 25642034248870), (25955966465561, 25955966465564), (26271132313555, 26271132313558),
  (26587526551837, 26587526551840), (26905144003832, 26905144003835), (27223979556100, 27223979556103), (27544028157065, 27544028157068),
  (27865284815790, 27865284815793)
]

def supportGrid310SharedP309D100N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP309D100N64[i.val]!⟩

theorem supportGridValid310SharedP309D100N64 : supportGrid310SharedP309D100N64.Valid (309/209:ℚ) (309/209:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay425_supportWords : Array ℕ := #[297453346529394567156598398346311585481637576172204865424995794820098360736056762573734905137912543398343554460011707957495430992330325634591269660543843946529723064295883508322655262789155832697177666567548825459455207984270663149412181721679867568340743165170803641745207931011120441246976850701428764822322394011503206108714771167071170267180213734911606343360120514649914714293303054422465866434570600697172325,
  840631591039547073609909306044720331238662132984729400938262276324783722928921158977930616732551869054404491396634326405739015308926803712357905850547463510874349369227952370970464053084485819638525945237197414399526412473092236973990290496559838196861153546332583754379012962687221308658509507198187920328384602901076857526038284229969492726156994405080065989352572639427825991630726427924995859843160296828663938,
  54886017697979226674623999668034736664125365122338519917914578104533401565862044446389179177892654735711226156861493421162816490777479984987762312351329268936819632646410453230561077565060832469743331359850886381102263256141540366599]

private def localReplay425_model : ClippedChartReplay 64 41 7 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay425_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2430206376837/2500000000000:ℚ),(324366829731/2500000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay425_tree : ClippedChartTree 41 7 1 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3229658209045664512397066351815376244104807323023654495212101566921828287777802257102831064461232819531603006563145649540059866988890376149744488166539110772996147517187490841699933916188609565380738425823342750270881987298835181403102500520259712 (-371981432939656910661/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3198601515073624760477164426049167890797415892101262654783963753948923600556575812350306083901891603530451908824098420118707164275979899395214930520576535166769606741758963260621867522721087931932697955393129694996146224961245218141596157133172864 (-368404424025980132463/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3204068453406781478787853814941972900662439353068219516219513983802604324496248415277278740717222912602234607469397742228706015748218892558797892141350730608210367343533072387492063135117879844324761851225091012478652894607764934157538675405414656 (-1845170434768231698843/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3020127238001427208279331851771069699732498826123688213969410745594110657195572110087990744666547381752264409363458341000560318575078257223954092050808561315526156524269841700429844109983080379942333682189034559802425352548450238713568350789259394 (-434810426505924219/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3152870761370914184417230758928426620945541082569155149881578776250940377044769733514645014338185577991457993122939386374738828579944159553952491024834221960950037073673113575862418208527617164699974950330230930403518785131965546553734016103874822 (-181568652453283497/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231373555758522673238929953621265134221495807690890484872776828192815785608057800830491831665738569085765023582135218678308840471402087805149641130930422553249146537141982873178925404529549368718863961027770802395228100532940255690586461016395904 (-186089497815472359327/50000000000000000000:ℚ) true))

private theorem localReplay425_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay425_model.capPower j) (localReplay425_model.caps j) (77/25:ℚ) := by
  decide +kernel

private def localReplay425_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤41) (j : Fin n) :
    Fin 41 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay425_supportThrough32 : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_supportThrough41 : ∀ j : Fin 9,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 9,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_support_checked : ∀ j,((localReplay425_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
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
  by_cases h41 : j.val<41
  · let offset : Fin 9 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay425_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay425_supportThrough41 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay425_tree_checked : localReplay425_tree.check localReplay425_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed342Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay425_model.core.parameters p X localReplay425_model.core.orders localReplay425_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay425_model.core.signs i (localReplay425_model.core.orders i 0))
    (bank : ∀ j,(localReplay425_model.bank j).eval (chartPoint p X)≤(localReplay425_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay425_model.core.orders localReplay425_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay425_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay425_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay425_model,asRow,Row.eval]
    simp
  exact localReplay425_tree.sound ⟨hCore,localReplay425_cap_checked,bank⟩ ranges localReplay425_tree_checked

theorem exclude300Mixed342Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (342:Fin 409)).1 (representativePattern (342:Fin 409)).2) : False := by
  rw [show representativePattern (342:Fin 409)=(localReplay425_model.core.orders,localReplay425_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay425_model.core.parameters.k:ℝ) (localReplay425_model.core.parameters.A:ℝ)
      (localReplay425_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay425_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay425_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay425_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)+(localReplay425_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay425_model.core.signs i (localReplay425_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed342Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay426_anchorFacts :
    (5621/5000 : ℝ)<cyclicRatio (309/100 : ℝ) (21267/25000 : ℝ) ∧
    scalarEnvelope (309/100 : ℝ) (100831/125000 : ℝ)<cyclicRatio (309/100 : ℝ) (21267/25000 : ℝ) ∧
    (175199/250000 : ℝ)*(3:ℝ)^(1/(309/100 : ℝ))≤1 := by
  let v0 : ℝ := (309/100 : ℝ)
  have h0 : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (309/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (21267/25000 : ℝ)
  have h8 : (⟨(21267/25000:ℚ), (21267/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21267/25000:ℚ)
  let v10 : ℝ := (3733/25000 : ℝ)
  have h10 : (⟨(3733/25000:ℚ), (3733/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3733/25000:ℚ)
  let v12 : ℝ := (28733/25000 : ℝ)
  have h12 : (⟨(28733/25000:ℚ), (28733/25000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28733/25000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (100831/125000 : ℝ)
  have h16 : (⟨(100831/125000:ℚ), (100831/125000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100831/125000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(24268202969/40000000000:ℚ), (6067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21267/25000:ℚ) (6067050742250,6067050742253)) (right:=powerIntervalFromScaled (21267/25000:ℚ) (6067050742250,6067050742253)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(28055923071/10000000000000:ℚ), (14027961537/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3733/25000:ℚ) (28055923071,28055923074)) (right:=powerIntervalFromScaled (3733/25000:ℚ) (28055923071,28055923074)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2574090157053/5000000000000:ℚ), (5148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100831/125000:ℚ) (5148180314106,5148180314109)) (right:=powerIntervalFromScaled (100831/125000:ℚ) (5148180314106,5148180314109)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(104268202969/40000000000:ℚ), (26067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(28055923071/5000000000000:ℚ), (14027961537/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(85205726442409/10000000000000:ℚ), (42602863221209/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7574090157053/5000000000000:ℚ), (15148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7574090157053/10000000000000:ℚ), (1514818031411/2000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(3408769070443/2500000000000:ℚ), (545403051271/400000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (104268202969/40000000000:ℚ) (13635076281772,13635076281775)) (right:=powerIntervalFromScaled (26067050742253/10000000000000:ℚ) (13635076281772,13635076281775)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20004264288957/10000000000000:ℚ), (20004264288961/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85205726442409/10000000000000:ℚ) (20004264288957,20004264288960)) (right:=powerIntervalFromScaled (42602863221209/5000000000000:ℚ) (20004264288958,20004264288961)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4570022903549/5000000000000:ℚ), (4570022903551/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7574090157053/10000000000000:ℚ) (9140045807098,9140045807101)) (right:=powerIntervalFromScaled (1514818031411/2000000000000:ℚ) (9140045807099,9140045807102)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14671178859259/10000000000000:ℚ), (7335589429633/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(2050024966691/1250000000000:ℚ), (16400199733533/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5466733244509/10000000000000:ℚ), (5466733244511/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(4009316216159/10000000000000:ℚ), (2004658108081/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(2664410570367/5000000000000:ℚ), (5328821140741/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(429977096449/5000000000000:ℚ), (429977096451/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(2995341891919/5000000000000:ℚ), (5990683783841/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(702627704329/625000000000:ℚ), (2248408653857/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(24169/125000:ℚ), (24169/125000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(429977096449/2500000000000:ℚ), (429977096451/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11241994143171/10000000000000:ℚ), (1405249267903/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (702627704329/625000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(1405249267903/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(14269480852619/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(21267/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num] using ((by norm_num : (5621/5000 : ℝ)<(702627704329/625000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (1405249267903/1250000000000 : ℝ)<(702627704329/625000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(175199/250000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay426_rateCell0 (p : ℝ) (ha : (309/100 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    0<affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (21267/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (21267/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (21267/25000 : ℝ) := by
  have hpI : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (21267/25000 : ℝ)
  have h6 : (⟨(21267/25000:ℚ), (21267/25000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21267/25000:ℚ)
  let v8 : ℝ := (3733/25000 : ℝ)
  have h8 : (⟨(3733/25000:ℚ), (3733/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3733/25000:ℚ)
  let v10 : ℝ := (28733/25000 : ℝ)
  have h10 : (⟨(28733/25000:ℚ), (28733/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28733/25000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(10/31:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (100831/125000 : ℝ)
  have h14 : (⟨(100831/125000:ℚ), (100831/125000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100831/125000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/309 : ℝ)
  have h18 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/309:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (10/9579:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(100831/125000:ℚ), (100831/125000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(378577942667/625000000000:ℚ), (6067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21267/25000:ℚ) (6057247082672,6067050742253)) (right:=powerIntervalFromScaled (21267/25000:ℚ) (6057247082672,6067050742253)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(27527434749/10000000000000:ℚ), (14027961537/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3733/25000:ℚ) (27527434749,28055923074)) (right:=powerIntervalFromScaled (3733/25000:ℚ) (27527434749,28055923074)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(85149614596267/10000000000000:ℚ), (17148375400581/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85741877002905)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85741877002905)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(642141300417/1250000000000:ℚ), (5148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100831/125000:ℚ) (5137130403336,5148180314109)) (right:=powerIntervalFromScaled (100831/125000:ℚ) (5137130403336,5148180314109)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(1628577942667/625000000000:ℚ), (26067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(27527434749/5000000000000:ℚ), (14027961537/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(17040933893153/2000000000000:ℚ), (85797988849053/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(1892141300417/1250000000000:ℚ), (15148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(1892141300417/2500000000000:ℚ), (1514818031411/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13619792588799/10000000000000:ℚ), (545403051271/400000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1628577942667/625000000000:ℚ) (13619792588799,13633416501252)) (right:=powerIntervalFromScaled (26067050742253/10000000000000:ℚ) (13621445361593,13635076281775)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(2494936494059/1250000000000:ℚ), (2004915860217/1000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17040933893153/2000000000000:ℚ) (19959491952472,20004183980271)) (right:=powerIntervalFromScaled (85797988849053/10000000000000:ℚ) (20004221177663,20049158602170)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1142235948603/1250000000000:ℚ), (4571348692821/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1892141300417/2500000000000:ℚ) (9137887588824,9140545504450)) (right:=powerIntervalFromScaled (1514818031411/2000000000000:ℚ) (9140045807099,9142697385642)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7319171356287/5000000000000:ℚ), (7360302468431/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14253124614263/10000000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14253124614263,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14253124614263,14269480852619)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(511918786927/312500000000:ℚ), (16400199733533/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(2730233530277/5000000000000:ℚ), (5466733244511/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(31286879537/78125000000:ℚ), (802763068361/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2639697531569/5000000000000:ℚ), (2680828643713/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(428651307179/5000000000000:ℚ), (107764051397/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-1617192493273/10000000000000:ℚ), (-202149061659/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨21267, 12500, -1⟩ ⟨21267, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-245289722917/2500000000000:ℚ), (-979573451199/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-3041592564171/10000000000000:ℚ), (-756720491051/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-569957607/4882812500:ℚ), (-232238161051/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9577108354661/10000000000000:ℚ), (9580870001381/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨1628577942667, 1250000000000, 1⟩ ⟨26067050742253, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10748143180517/10000000000000:ℚ), (-2684574789979/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-9508318124679/5000000000000:ℚ), (-19016636249357/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3733, 3125, -3⟩ ⟨3733, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-26676464187/5000000000000:ℚ), (-52347921349/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-26676464187/2500000000000:ℚ), (-52347921349/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(14755303820791/2500000000000:ℚ), (29715870150243/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(3682156839151/625000000000:ℚ), (14831761114447/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(1456366673021/80000000000:ℚ), (183913837819143/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(5304490133443/2500000000000:ℚ), (4316989643227/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(5356177863189/2500000000000:ℚ), (171952837859/80000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨17040933893153, 16000000000000, 3⟩ ⟨85797988849053, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-276144198603/10000000000000:ℚ), (160236763379/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(59494926541/2500000000000:ℚ), (123911863383/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(95304222707/10000000000000:ℚ), (12433983457/1250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(10062972857/2000000000000:ℚ), (13333351603/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(1197236931639/2000000000000:ℚ), (46838120463/78125000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8762782256741/10000000000000:ℚ), (8825413981709/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10462154961313/10000000000000:ℚ), (1363547492987/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4583879293113/5000000000000:ℚ), (4813548443733/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9218073450511/10000000000000:ℚ), (4840215146939/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(696800305817/2500000000000:ℚ), (2874736886781/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(16032899380981/5000000000000:ℚ), (34731723755947/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-268584861579/1250000000000:ℚ), (-2148678892631/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨100831, 62500, -1⟩ ⟨100831, 62500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1106178637639/10000000000000:ℚ), (-551902183317/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3429153776681/10000000000000:ℚ), (-3410755492899/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(209/100:ℚ), (21/10:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6368490845247/10000000000000:ℚ), (6382189398733/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100831/125000:ℚ) (6368490845247,6382189398733)) (right:=powerIntervalFromScaled (100831/125000:ℚ) (6368490845247,6382189398733)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3429153776681/10000000000000:ℚ), (-3410755492899/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(1892141300417/1250000000000:ℚ), (1514818031411/1000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-1132696120503/5000000000000:ℚ), (-45031883991/200000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-891461059/3200000000:ℚ), (-694629650231/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨1892141300417, 1250000000000, -1⟩ ⟨1514818031411, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(256563179959/5000000000000:ℚ), (21368864393/400000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(24169/125000:ℚ), (24169/125000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(883414420537/5000000000000:ℚ), (1767758824909/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(90660645181/10000000000000:ℚ), (94437496523/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(90660645181/10000000000000:ℚ), (94437496523/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(36748388629/5000000000000:ℚ), (74323780951/10000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(36748388629/2500000000000:ℚ), (74323780951/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1219806689339/2000000000000:ℚ), (6424601189757/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (100831/125000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7360302468431/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4571348692821/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (16032899380981/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(6424601189757/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(100831/125000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7360302468431/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4571348692821/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(16032899380981/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (6424601189757/10000000000000 : ℝ)≤(16032899380981/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary309d100To31d10 (p : ℝ) (ha : (309/100 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    1<affineFrameK (309/100 : ℝ) (5621/5000 : ℝ) (0 : ℝ) p ∧ affineFrameK (309/100 : ℝ) (5621/5000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (175199/250000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (309/100 : ℝ) (31/10 : ℝ),
      0<affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (21267/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (21267/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (21267/25000 : ℝ) := by
    intro x hx
    exact localReplay426_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay426_anchorFacts.1 localReplay426_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(309/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(175199/250000 : ℝ))).trans localReplay426_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem supportGridValid310SharedP31D10N64 : supportGrid310SharedP31D10N64.Valid (31/21:ℚ) (31/21:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[285532529103417543904183222646298733964641445195628761410630796058378536041519110487503145373558790092918058973272823840145417113676876657329046784899032215482135063018534540900276251853241474838521987148829991098135733520084345343195232602527166623340988973466919541350028229426117775860725931728142447177372346976684572869104773304606133018025677983110806618623074392767404165491062803079514216379314867564475381,
  887652614992520786959194952023853878695446863432073847448119534802142448614597179489159738052848002084689946339095457228392579882274035642766301208377844390604651195624667007954833251895991586444631614101370151707000137943188005499542225432076990554785415607144886000275270531932290960771711558376589493761523914856059450888616506200246534569406261994401272863746141854898954997037611772742109666655481197418113914,
  3370331918648465646832035247715488426079733999629425]

private def localReplay428_model : ClippedChartReplay 64 34 7 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4735143475807/5000000000000:ℚ),(574141506613/2500000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9722967182619/10000000000000:ℚ),(40182659451/312500000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay428_tree : ClippedChartTree 34 7 1 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3251665599977413649746930351804845206061535403327936200825831835901038613997878325325483241870524332126036965319721639802116465544566444509392931236436997753436153543739342474675793927410949293273295887325293197731276163561507594556615498676383874 (-1872580926055749333207/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3219872272739060157809907713983624222289279876310859893786723830908382908341811903963554835651168427075545758029270405852413647319369758332191286392540039020644092433712687764094085757423941155519044286030514888091153343108515199161757326321692800 (-18542715991963331643/5000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2962875093048230332963847596013477815451973278783155223663216039376976687233250497914611016591466098554932290087484541029416204244574899428748520877293011058843270581364651605335777946888221942319427041401407802537342946553669199118471798188830848 (-853135586877914878029/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3169235631605083960220589670552226479940857749944556368381454772379020691410635134506864387204079757152524105289813651225312430897462887745846602314155150741804344883780640913672479485384312877428193249218124575162544328207337809514745162895208710 (-1825110774821194577217/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3246281308557520110750410557136620594282490980513702553809188216229821251377769186001642665946925003270070195404107015055371478817033211994319483961492356760938607067941712043985810651182894278239255876985197286587683599220952783415533706036699264 (-1869480116003662334943/500000000000000000000:ℚ) true))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def localReplay428_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤34) (j : Fin n) :
    Fin 34 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay428_supportThrough32 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough34 : ∀ j : Fin 2,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 2,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_support_checked : ∀ j,((localReplay428_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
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
  by_cases h34 : j.val<34
  · let offset : Fin 2 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay428_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay428_supportThrough34 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed342Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay428_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay428_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay428_model,asRow,Row.eval]
    simp
  exact localReplay428_tree.sound ⟨hCore,localReplay428_cap_checked,bank⟩ ranges localReplay428_tree_checked

theorem exclude300Mixed342Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (342:Fin 409)).1 (representativePattern (342:Fin 409)).2) : False := by
  rw [show representativePattern (342:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed342Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay429_supportWords : Array ℕ := #[361078988264074545200201683573811930124752739674152286231100016163063009890512703874236461904456002860050408912156240030884749015071220056390218809412166011144905898349651262319378493729440247734926064918674603329805996458444174291828862016928568666318065738978499985875774370129019337736123472965492292279200899953135630090414478441123772187971515194183701036145737486510168000349121794345894243033754916820344673,
  137669146379678011678275341004501309110617040769320371115419185494545624033910450725139704961275969870346357429362126956051611673041927220543477134572494209926564342817998808846314233085637339780672700742444959425154037014181965840439321857523247771495114728505627652309343605444146315181994285966503454888264746998482065087808095261783566355237310291603016265665]

private def localReplay429_model : ClippedChartReplay 64 30 6 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay429_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay429_tree : ClippedChartTree 30 6 1 :=
  .split 2 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3233367005557708805404575539671729279767242210280592202385202506864836334395932621916660912368846969660175148840636518699429716546348412631119699031509722246274520095803330949301859945065392577317124852324058284201542455090168497782496078380826752 (-232755378799865491371/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2907085952136697829521985046912793145520497165259512556027743400701701742647079276996350664455660661452013619750491150412836824467830849735345159256577362319851244270496880972380038047925009720194859251513329985808991241876394464856291994031894656 (-167414309222320971/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3211705179264557221407989264967142151169698686328788485127065869362206635943401241892236281890872332934892935503841784185266378180784577848542725354492785524830324262587105420250065250155986153126739839624749519352963081147926168612055457614528771 (-36991365926503929/10000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3124483304832673681713052814838653131390395419666353481031584917626409118711739806056353668041924709815011602673000290940287664632105683466222164174333892723965345397624220660915261093441291566078794263386184756444868790617933904657028950506340611 (-359867734238001701367/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3188795783099172606353382417734942141399837966627908251129547670110382610411505820809359779933425359609743403651343263703122478038832115172952420231532773334327350336809283115026166124423684766779500909808543585026398735490277677732833569017168131 (-459093792558938103/125000000000000000:ℚ) true))

private theorem localReplay429_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay429_model.capPower j) (localReplay429_model.caps j) (77/25:ℚ) := by
  decide +kernel

private theorem localReplay429_support_checked : ∀ j,((localReplay429_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 30,((localReplay429_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay429_tree_checked : localReplay429_tree.check localReplay429_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed353Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay429_model.core.parameters p X localReplay429_model.core.orders localReplay429_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay429_model.core.signs i (localReplay429_model.core.orders i 0))
    (bank : ∀ j,(localReplay429_model.bank j).eval (chartPoint p X)≤(localReplay429_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay429_model.core.orders localReplay429_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay429_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay429_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay429_model,asRow,Row.eval]
    simp
  exact localReplay429_tree.sound ⟨hCore,localReplay429_cap_checked,bank⟩ ranges localReplay429_tree_checked

theorem exclude300Mixed353Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (353:Fin 409)).1 (representativePattern (353:Fin 409)).2) : False := by
  rw [show representativePattern (353:Fin 409)=(localReplay429_model.core.orders,localReplay429_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay429_model.core.parameters.k:ℝ) (localReplay429_model.core.parameters.A:ℝ)
      (localReplay429_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay429_model.core.orders localReplay429_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay429_model.core.orders localReplay429_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay429_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay429_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay429_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay429_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay429_model.core.parameters.firstTail:ℝ)+(localReplay429_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay429_model.core.signs i (localReplay429_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed353Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay430_supportWords : Array ℕ := #[335263282297651115322718878755084642033966386857370181751355289791939784124385454805512958435523268528029214040356893373993754272277521940269785905230864602138372066251957359534454111627558911889065316669906754374457320371508331237413347543698826126787501913436336765896821080109791792864462608324028784244153384378365133012784374413385536637516556211845159933271904723718493159615735051950042733410129413801726506,
  116336136058837201155602167201207745929308625092983844080616662792821217283956168648075530522664746647995937596412265201338679268502020440775394037791282573996383867257534288615543969295879119546530725504572573024748646419802892224403777835694729155060290604016821390010774461292287644926746396825148195456779914027151254809218604775366343912483077338402450587645977501899825050773921107526558989107581046880793913,
  649295373225584882085219131874706990053229254798803]

private def localReplay430_model : ClippedChartReplay 64 34 8 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,true],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay430_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(233247023347/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9722967182619/10000000000000:ℚ),(40182659451/312500000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(255167721661/625000000000:ℚ),(30430522519/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay430_tree : ClippedChartTree 34 8 1 :=
  .split 1 false
  (.split 2 false
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3249939443788032916665139707438580149695719693530722938454286685757362486937237325970674349576793601791362102797437852791673311007809272587696729573791901640457311529400473115191467049475319334056297517530425537670298706734638611893123276681810050 (-935793437524617650757/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3225889686919969260867680306343535997243181150616423526887310298756411138075607692828477231571041965635469873280954686207895374006431204726528615547682877616662532545181977503995199277255180926875861372755709765828933311198796831219259612541317250 (-9288684817902957/2500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2713004978908894971147070758583936257865130091522753959900060707929901385087404274802447040929480576794367014218384139304674951492104226562117243184320446446997946378832571732005303256633719190121003626738221945404208763546819681879164391845204098 (-156237507723786609/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3230649242690751455050540363084532419627466844404607992897738327604266875166663989303484127747316112696086403694931342519479815353665050240392138794397751439478157273191117731825590769722125263317950042177778189205172156247832893842764736552894725 (-93023893961251083/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3157081820860728851927542628732160191658008684270966724845072032411386069199093031172187691851524121867139619129832066029372103492887928077584637246377345453784655352523925291278267018803726313737219165186333769404388892344985402389255768188256517 (-11363197604148183/3125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3213111947981375282126649182923129030755782884201586895173327350198831280497083027422808352750449052202790060889406098491438304270960141600343423913524762482911050045811979119184638411177315158900325735800035799376535026463295845421641572238885125 (-14803027695378230589/4000000000000000000:ℚ) true))

private theorem localReplay430_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay430_model.capPower j) (localReplay430_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def localReplay430_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤34) (j : Fin n) :
    Fin 34 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay430_supportThrough32 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough34 : ∀ j : Fin 2,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 2,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_support_checked : ∀ j,((localReplay430_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay430_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay430_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h34 : j.val<34
  · let offset : Fin 2 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay430_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay430_supportThrough34 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay430_tree_checked : localReplay430_tree.check localReplay430_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed353Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay430_model.core.parameters p X localReplay430_model.core.orders localReplay430_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay430_model.core.signs i (localReplay430_model.core.orders i 0))
    (bank : ∀ j,(localReplay430_model.bank j).eval (chartPoint p X)≤(localReplay430_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay430_model.core.orders localReplay430_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay430_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay430_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay430_model,asRow,Row.eval]
    simp
  exact localReplay430_tree.sound ⟨hCore,localReplay430_cap_checked,bank⟩ ranges localReplay430_tree_checked

theorem exclude300Mixed353Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (353:Fin 409)).1 (representativePattern (353:Fin 409)).2) : False := by
  rw [show representativePattern (353:Fin 409)=(localReplay430_model.core.orders,localReplay430_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay430_model.core.parameters.k:ℝ) (localReplay430_model.core.parameters.A:ℝ)
      (localReplay430_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay430_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay430_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay430_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)+(localReplay430_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay430_model.core.signs i (localReplay430_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed353Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay431_supportWords : Array ℕ := #[833022146412028444819169175844761470525835236987040613589799929053541543051007587987768957007066512052350352828221206154425105472743296722816427005735125892609400604344107159941599877752404726426505384865777971732021600732071449832980993459244409707881688235820606041662765885826154082022634996669088436044767540937824307186612226917931043144994039610867777851835203607316103184863036587475185246030358234143910289,
  4160412511377282427882183976041287323268095789147520497143841389002420347038650180639878538411605843426071209868996423200858157070214223762545110293717526920517375325912775628224363629815589346344443393129552097380633863097306253121909800195297606235060811421227224471455292895668579443794833055804738314116797]

private def localReplay431_model : ClippedChartReplay 64 28 7 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay431_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2430206376837/2500000000000:ℚ),(324366829731/2500000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(321520889263/2500000000000:ℚ),(302097926173/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10713584504463/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay431_tree : ClippedChartTree 28 7 1 :=
  .split 1 false
  (.split 1 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3233550818752446041775742745598252789876135723737586750201941051050256547488412879876967099288934548140984217298077809028429572874024213921368601227653122270659223028218846673184047365393478767099755917124187997008407773298559250123581312295407872 (-93107446897272798633/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3213805655904777505023866571727665567665275125446061915597755437180873560245308654935440146176848606535492309271876134572774199168969368433422800036738816909282290001995927951334692838373623492533496951542000327642775562060512471134806799346303232 (-231347242441241259/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3193356965440575824908936453987251368705149472131417932107426551027555532085818708121300484029003128024487348892806818895148057294806150240249632486421527176005195451192116653923393176355755066898651603243280640765604539558750767428091226214367488 (-183900189013385793/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3069402588360771823423821378622644253476700227445192085917432920399904672858799811658892469206726975072400344541039834556398295789626053094489429786932407955235192491179503318394683471154796711256459842828522101855364938939751491202971839925321984 (-8838093186990267/2500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3155250799725619009207149128395791961724315356667539450230832909478850965738219258558387797988182398409037632760635464260719717733590514572543065214453889059105126957563341245490856589849983096066491722316937853395819608684607611474538487912595712 (-9085285720313714103/2500000000000000000:ℚ) true))

private theorem localReplay431_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay431_model.capPower j) (localReplay431_model.caps j) (77/25:ℚ) := by
  decide +kernel

private theorem localReplay431_support_checked : ∀ j,((localReplay431_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 28,((localReplay431_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_tree_checked : localReplay431_tree.check localReplay431_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed360Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay431_model.core.parameters p X localReplay431_model.core.orders localReplay431_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay431_model.core.signs i (localReplay431_model.core.orders i 0))
    (bank : ∀ j,(localReplay431_model.bank j).eval (chartPoint p X)≤(localReplay431_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay431_model.core.orders localReplay431_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay431_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay431_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay431_model,asRow,Row.eval]
    simp
  exact localReplay431_tree.sound ⟨hCore,localReplay431_cap_checked,bank⟩ ranges localReplay431_tree_checked

theorem exclude300Mixed360Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (360:Fin 409)).1 (representativePattern (360:Fin 409)).2) : False := by
  rw [show representativePattern (360:Fin 409)=(localReplay431_model.core.orders,localReplay431_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay431_model.core.parameters.k:ℝ) (localReplay431_model.core.parameters.A:ℝ)
      (localReplay431_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay431_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay431_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay431_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)+(localReplay431_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay431_model.core.signs i (localReplay431_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed360Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay432_supportWords : Array ℕ := #[807342506491565588452418530734411658615069731665457374016420062430139768880188517203661265684925196138959871005464842461822713073181269739579469566008264038723386895973102703531275295404599686703641823447789606973048492946943112281861519442281101321875012225382188691512394995852140942947674453268852193167751257499273923949860022093759578571557205357722251270187969613980961221922751450069342488985648132461218836,
  652815401639268888163821555366078319700583355724120831408365426619044883015167426574317641277135899272261418290592933992870907637426546277928881255505692628557278740367068460039734638043784224808165870798268998953831764143725139628332211397990493457783296756]

private def localReplay432_model : ClippedChartReplay 64 26 6 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay432_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4735143475807/5000000000000:ℚ),(574141506613/2500000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(535330647669/500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay432_tree : ClippedChartTree 26 6 1 :=
  .split 1 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3251545836186935415218811155341112384497601066052920093641679695472885130625585840886260782765778266098350941895259482127572719245432090136247265289916192785963560704284613538699307322988097198747728138743426088707996319613660686650274471584952576 (-936255970902373394049/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3225508125422206864229379773801623263935606950143690174799389401903892986691548643214355520129964817230406949076834093013544950828733215468334221925533958028816389766191345182768815206491325086234850413933170735742361254517929437229923399100924160 (-11609482480165233/3125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3084723732007676326639959833798509821506744149664823208056306918653885376294956356250141885927153884178755824199390172949824614667469553645172816658200975400030325929721541867896594984987224261722583914246202527475359186665128147061107339748311296 (-88822088627494767/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3170027927163753828999238759670208240093556608988331899282670654609463216570427818385700734361199469156742454613027190053794404521682636470587949016577983279620152912336301860056118075312272971965687897366261631058619317285393248998830490562199808 (-912783529982749118601/250000000000000000000:ℚ) true))

private theorem localReplay432_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay432_model.capPower j) (localReplay432_model.caps j) (309/100:ℚ) := by
  decide +kernel

private theorem localReplay432_support_checked : ∀ j,((localReplay432_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 26,((localReplay432_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay432_tree_checked : localReplay432_tree.check localReplay432_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed360Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay432_model.core.parameters p X localReplay432_model.core.orders localReplay432_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay432_model.core.signs i (localReplay432_model.core.orders i 0))
    (bank : ∀ j,(localReplay432_model.bank j).eval (chartPoint p X)≤(localReplay432_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay432_model.core.orders localReplay432_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay432_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay432_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay432_model,asRow,Row.eval]
    simp
  exact localReplay432_tree.sound ⟨hCore,localReplay432_cap_checked,bank⟩ ranges localReplay432_tree_checked

theorem exclude300Mixed360Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (360:Fin 409)).1 (representativePattern (360:Fin 409)).2) : False := by
  rw [show representativePattern (360:Fin 409)=(localReplay432_model.core.orders,localReplay432_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay432_model.core.parameters.k:ℝ) (localReplay432_model.core.parameters.A:ℝ)
      (localReplay432_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay432_model.core.orders localReplay432_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay432_model.core.orders localReplay432_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay432_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay432_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay432_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay432_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay432_model.core.parameters.firstTail:ℝ)+(localReplay432_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay432_model.core.signs i (localReplay432_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed360Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay433_supportWords : Array ℕ := #[252142177931727374287741313472521298175192574118702806421510585134027772452015853261193787945896220629707978439472650775385702429292421684215555991522652082602747577501542431952487807321259476588847727525824636539066334942268814432066158933783081634720410736881143560385111788138307457546780737808092569857497946500985794264287014949007589086750204586571769424296509270972844424843493618007374652447393976547394392,
  4456882980680035559518940781877502397268920068058153748502768854808829227174797046202523164440642223045478415846986002865309649212290656101915689049688706000627604595139504828110773263201710877724049683574613015021875629275327407932961604491187954298494937513]

private def localReplay433_model : ClippedChartReplay 64 26 8 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay433_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(47155923287/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1023010360911/2500000000000:ℚ),(-16655452717/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(1023010360911/2500000000000:ℚ),(763178513483/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay433_tree : ClippedChartTree 26 8 1 :=
  .split 1 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3230849699874639293876317678162911736376042737286995256815378897074383781839971688592883724892846142852727813540129300788061701082756756495612497501553953562432165674359059322440750736705516976792043278710943965427649256415168366348182160824443136 (-74423736751463826351/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3218958676620961132578987966507339910748868668236691498948317011340453091023644730159925863476378151411903105782667234570818624698396330768139587832427747436783644995381307429590705052802850400035115163486317141218366038640026050948346534696702208 (-370749097373311412973/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2879634466030610395195497279523204369505790598112594636187740745756050447743015245095564310137343510228724483582832448343697125603398618965390484974435272075577154931939348388739096727888029596739032726718747638307788309316484366410099025882423426 (-829167134422975467/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3190652929306455014369379045238219623076135358656891687864545898278743334108691135048632473448065534037707371475237713082357068438891253282320917658267338247691437365717055907959974772655674002152195245842175577090256447267463841831271302130041091 (-918722345449806399/250000000000000000:ℚ) true))

private theorem localReplay433_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay433_model.capPower j) (localReplay433_model.caps j) (77/25:ℚ) := by
  decide +kernel

private theorem localReplay433_support_checked : ∀ j,((localReplay433_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 26,((localReplay433_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_tree_checked : localReplay433_tree.check localReplay433_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed363Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay433_model.core.parameters p X localReplay433_model.core.orders localReplay433_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay433_model.core.signs i (localReplay433_model.core.orders i 0))
    (bank : ∀ j,(localReplay433_model.bank j).eval (chartPoint p X)≤(localReplay433_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay433_model.core.orders localReplay433_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay433_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay433_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay433_model,asRow,Row.eval]
    simp
  exact localReplay433_tree.sound ⟨hCore,localReplay433_cap_checked,bank⟩ ranges localReplay433_tree_checked

theorem exclude300Mixed363Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (363:Fin 409)).1 (representativePattern (363:Fin 409)).2) : False := by
  rw [show representativePattern (363:Fin 409)=(localReplay433_model.core.orders,localReplay433_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay433_model.core.parameters.k:ℝ) (localReplay433_model.core.parameters.A:ℝ)
      (localReplay433_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay433_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay433_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay433_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)+(localReplay433_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay433_model.core.signs i (localReplay433_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed363Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay434_supportWords : Array ℕ := #[920833526290388229537776899717266316825134553805603156858914308444755623843065907926106631709126506750677257993433454527604122776431802899209248831099872393321483127167421254871143134863420927406782774789969823275644725266836077160060745081328972364977413626513657887145821279846706944864839123278640627520677565321998246837298356710815362088117714990911407306050039345046034379355065519482719951777947345066909194,
  10111333864320100821439978577717464373010336305628888398217998852555894016870800379542092621570006126876]

private def localReplay434_model : ClippedChartReplay 64 20 4 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,false],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay434_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay434_tree : ClippedChartTree 20 4 1 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251396899833313477656319219299157399298062369651523602899990606932216092863676359169550274199844363398747619726175391852535855775992422083560044189466167082908407756649341191248785025115455504194579571973809351060553816714747058400274272678347008 (-29256658419958661529/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2937406351452532444246304184966279890005669600205126708904534475468841954288607722340224689968415289942701041481218193105565156693799052907499300098036749731316086853619749139147128189847316218995717413368359566004313760580603135030166887339569280 (-5286262994808549/1562500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3206618552176456200170509320200228478065443540708583407821736827009065045648319683246480232571448901408944806799193451703261920651869762904293241052693785881264741588736325365716225679107964787610427732512429484217880578125285078292478218809770241 (-92331951651937269/25000000000000000:ℚ) true))

private theorem localReplay434_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay434_model.capPower j) (localReplay434_model.caps j) (309/100:ℚ) := by
  decide +kernel

private theorem localReplay434_support_checked : ∀ j,((localReplay434_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 20,((localReplay434_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay434_tree_checked : localReplay434_tree.check localReplay434_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed363Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay434_model.core.parameters p X localReplay434_model.core.orders localReplay434_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay434_model.core.signs i (localReplay434_model.core.orders i 0))
    (bank : ∀ j,(localReplay434_model.bank j).eval (chartPoint p X)≤(localReplay434_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay434_model.core.orders localReplay434_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay434_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay434_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay434_model,asRow,Row.eval]
    simp
  exact localReplay434_tree.sound ⟨hCore,localReplay434_cap_checked,bank⟩ ranges localReplay434_tree_checked

theorem exclude300Mixed363Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (363:Fin 409)).1 (representativePattern (363:Fin 409)).2) : False := by
  rw [show representativePattern (363:Fin 409)=(localReplay434_model.core.orders,localReplay434_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay434_model.core.parameters.k:ℝ) (localReplay434_model.core.parameters.A:ℝ)
      (localReplay434_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay434_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay434_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay434_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)+(localReplay434_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay434_model.core.signs i (localReplay434_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed363Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay435_supportWords : Array ℕ := #[812729230745652967036506672774167611359779205670558235620663553898659677261152639930627709362292778659881188295622786135871298656078110637826247140807396061397314445834220124979674683183068707736682347447901338885334130551150117417084302761422190655112662841702237106449882715978223158745211972515770884375507323982417456844457167816735414722211480854687945339554653676444446261526864815006160101959141842673572277,
  331490376765825764441386228315584971410961614104313055037233584341617877046527983014346156557099443805972872851103024593036437810095996606028232027187516752102292212846306124992888035849478408132085973315832148833898508909930113807967320813797585856232951533213066370759285593948169176677919347685432988122131242106828558321891237055224745444510050572652626635167704685849130554142138556075127293022271711796038236,
  149846866915693150058032674096327714667100320029440149859701902628696412376913428943884979869163487070500037791879516038244545757684476023236870038931963964]

private def localReplay435_model : ClippedChartReplay 64 38 7 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay435_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2430206376837/2500000000000:ℚ),(324366829731/2500000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay435_tree : ClippedChartTree 38 7 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3231107772870736959414981021008160982896906945681259398429946375936760783993774982650241385739291736460283043683815078910335924976544806492104294196526046827004312754277749638158024493659369067232125440877407684281613079351188724704507711605596416 (-930370986153162887871/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3202683538065389960290780045898636283400957762837893308580913811049981626172714827469257947359573456364748828169740169552789803655433876307851179320582087949670998172142833854651966457425775964767545859055924960977258100248052692404606380885147904 (-184437290156230542891/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3202730214166420570580478214318866907909422380535627927358919755422920079670301159823028563651839868104827969863531910296993077138649072452902883473306271226366483517483377478649587753975887168313497598568198594931505600050071603591622602790273280 (-115274986394291281029/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2962924868734094633233084331666851526106763313562446103608746545770071615670427957951588861012278256818015785438028334497799218172350247345033334641694800010383376206338048944535493504258189087467603395605591520301079304798797621188240955052232832 (-170629981772007633/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3132342679859872007534874342999263633940893352922299664509835116504414987596554678070995381784911522059692853387247408054050400825164048999193368791303369454354713043654534378332856604196475235120352025901684992315572797850659921569010898437406981 (-3607729540795580361/1000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198888213647306736413121807212714973818152768641921523121865834971546753103575280905906015911549654299569528679067868207549725315552613527763501539966438261621216625912695781781431671628040096991017348160738374455854197582536081164539263989317893 (-92109361414444161/25000000000000000:ℚ) true))

private theorem localReplay435_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay435_model.capPower j) (localReplay435_model.caps j) (77/25:ℚ) := by
  decide +kernel

private def localReplay435_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤38) (j : Fin n) :
    Fin 38 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay435_supportThrough32 : ∀ j : Fin 32,((localReplay435_model.core.support (localReplay435_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay435_model.core.support (localReplay435_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay435_supportThrough38 : ∀ j : Fin 6,((localReplay435_model.core.support (localReplay435_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 6,((localReplay435_model.core.support (localReplay435_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay435_support_checked : ∀ j,((localReplay435_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay435_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay435_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h38 : j.val<38
  · let offset : Fin 6 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay435_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay435_supportThrough38 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay435_tree_checked : localReplay435_tree.check localReplay435_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed365Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay435_model.core.parameters p X localReplay435_model.core.orders localReplay435_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay435_model.core.signs i (localReplay435_model.core.orders i 0))
    (bank : ∀ j,(localReplay435_model.bank j).eval (chartPoint p X)≤(localReplay435_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay435_model.core.orders localReplay435_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay435_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay435_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay435_model,asRow,Row.eval]
    simp
  exact localReplay435_tree.sound ⟨hCore,localReplay435_cap_checked,bank⟩ ranges localReplay435_tree_checked

theorem exclude300Mixed365Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (365:Fin 409)).1 (representativePattern (365:Fin 409)).2) : False := by
  rw [show representativePattern (365:Fin 409)=(localReplay435_model.core.orders,localReplay435_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay435_model.core.parameters.k:ℝ) (localReplay435_model.core.parameters.A:ℝ)
      (localReplay435_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay435_model.core.orders localReplay435_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay435_model.core.orders localReplay435_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay435_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay435_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay435_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay435_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay435_model.core.parameters.firstTail:ℝ)+(localReplay435_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay435_model.core.signs i (localReplay435_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed365Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay436_supportWords : Array ℕ := #[998414997779268144023179717370164676741557847396257539944259099588821001451775677105231004867635931044675625349443810894969142311279851335261591381110535967345812677471127388074285072103436942879607595643760940295864392770513943465683128883414576304273259796078070629129274933537740827267594045474956729141682019248753592048114259657257179345371573310433279012798872050447296316763558681880004441110858502377559615,
  2388178705352758212864387886865346898331232634391762918690364727229172302666443063717843849841606549360124177605410346557552678288029105264611383783538007963102525227657439099703125340313048287428947248397415205287457596645534696589979661946928681751089234681191078762953856008105536074796418406268851830151855578776653863127601370450226]

private def localReplay436_model : ClippedChartReplay 64 29 6 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay436_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9722967182619/10000000000000:ℚ),(40182659451/312500000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay436_tree : ClippedChartTree 29 6 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3251436699544459980267906367579107230196163801812118194011572736714293560311509021495595042330147845660917094630173915693886758882385035282607231486157684504603739175905267068794260003887858490773875673811009984989786290074845276267511097052434688 (-1872449047499256802557/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3218876185989285649864387127871806760795692891561986470208446211260883592027643381017095605063205393464588777993229076780299572754578557391972123062021281496674612478707103419424897653342432448907457819969470551593311969649466005512064094133944576 (-185369802707698641/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2981453561745596867250734434987899286572463841681909825739551387401853520765382986139608536192924278553880726693972463223897043179798239844711311085928743686243510881676034882699723397441589796748481096613892957555387333662670693546309459180130432 (-171697017285869517/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3149649276898029388505977139639550365706322499788885768047063303858745051179680274903053279730042016165556382587442470149053256319464114573857031193205034642054885696680836779055286336383212303389150456073589590374615892643409254380657775747924228 (-90691567831323789/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3251562896926988350694710455614323859383958625980493309048045109715362321609418490380641240807060660184564006363672953319468424473003465162798519429810260437650613711588972653247942644664491620622578202290002787807731071059000787552533877917024516 (-58516304107308199359/15625000000000000000:ℚ) true))

private theorem localReplay436_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay436_model.capPower j) (localReplay436_model.caps j) (309/100:ℚ) := by
  decide +kernel

private theorem localReplay436_support_checked : ∀ j,((localReplay436_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 29,((localReplay436_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay436_tree_checked : localReplay436_tree.check localReplay436_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed365Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay436_model.core.parameters p X localReplay436_model.core.orders localReplay436_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay436_model.core.signs i (localReplay436_model.core.orders i 0))
    (bank : ∀ j,(localReplay436_model.bank j).eval (chartPoint p X)≤(localReplay436_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay436_model.core.orders localReplay436_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay436_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay436_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay436_model,asRow,Row.eval]
    simp
  exact localReplay436_tree.sound ⟨hCore,localReplay436_cap_checked,bank⟩ ranges localReplay436_tree_checked

theorem exclude300Mixed365Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (365:Fin 409)).1 (representativePattern (365:Fin 409)).2) : False := by
  rw [show representativePattern (365:Fin 409)=(localReplay436_model.core.orders,localReplay436_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay436_model.core.parameters.k:ℝ) (localReplay436_model.core.parameters.A:ℝ)
      (localReplay436_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay436_model.core.orders localReplay436_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay436_model.core.orders localReplay436_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay436_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay436_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay436_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay436_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay436_model.core.parameters.firstTail:ℝ)+(localReplay436_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay436_model.core.signs i (localReplay436_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed365Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay437_supportWords : Array ℕ := #[159459232978098121338150953729798914854413841559657784939327306026314428365325064753446968288945550108831642571369628165830382712598213276417442923862896437431670875606748189149293103363741205783898932607288529827940600656664249659500928286058135775275325332314364629678974378053272615295847824058981687662577253973060317520703588460267816653769868313313555118472076287587941038259746949667824750935206933987906681,
  110926272259622203192305526547793653744453778509867472788816656872965942764211777470178044308313856879962011954306544741388207577032328983571219311213987585279453883740243747793569214839802950160646432340071]

private def localReplay437_model : ClippedChartReplay 64 24 6 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay437_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10713584504463/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay437_tree : ClippedChartTree 24 6 1 :=
  .split 1 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3233320694113717449043223936513950694491294949583197811022377379463441684483437685443786440375273351812268894413736717046344927977733282844446404960555218652811749684173880501647420151814279057246461652337353134945667185846717787810822855976534146 (-186201636767138462673/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3224433142517286825339319828924827647037151472758350374573510456687466182201993539043793490895867060174106021963457202257564913895667129130814335922178186380131024777465777390780283333863552492162151168942597024869625836089958572127784199263138048 (-1856898167403373185891/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3094368806509385945369755099552839954169879081923447212274448868944022943892461698215711112304569533021387107649790256760836998857754375098768005967095956058596049621720979987629262746853027215885564529379271929903150698195747469059668017428037888 (-89099811328235223/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3178709056829010527201371750978401790900884789544663783961361735252362188897007569400440857217998999343846869220922523312502268801323081956259502011966150360150774909883554304625738012613171025336486705602837746765215974399003305007603365442748672 (-366113283333514873173/100000000000000000000:ℚ) true))

private theorem localReplay437_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay437_model.capPower j) (localReplay437_model.caps j) (77/25:ℚ) := by
  decide +kernel

private theorem localReplay437_support_checked : ∀ j,((localReplay437_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 24,((localReplay437_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay437_tree_checked : localReplay437_tree.check localReplay437_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed367Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay437_model.core.parameters p X localReplay437_model.core.orders localReplay437_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay437_model.core.signs i (localReplay437_model.core.orders i 0))
    (bank : ∀ j,(localReplay437_model.bank j).eval (chartPoint p X)≤(localReplay437_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay437_model.core.orders localReplay437_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay437_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay437_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay437_model,asRow,Row.eval]
    simp
  exact localReplay437_tree.sound ⟨hCore,localReplay437_cap_checked,bank⟩ ranges localReplay437_tree_checked

theorem exclude300Mixed367Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (367:Fin 409)).1 (representativePattern (367:Fin 409)).2) : False := by
  rw [show representativePattern (367:Fin 409)=(localReplay437_model.core.orders,localReplay437_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay437_model.core.parameters.k:ℝ) (localReplay437_model.core.parameters.A:ℝ)
      (localReplay437_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay437_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay437_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay437_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)+(localReplay437_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay437_model.core.signs i (localReplay437_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed367Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay438_supportWords : Array ℕ := #[134493264343617865807546451572597959974671396422279457811903169047353253004521904708395154265855233137179923074698414745813927381233858497611408362019562362870894645844268916244984484285046444276355533839356929914664512641456527467833877937712217744509419568404056299438446994324687194145902385337924227478975967354598527236262504687428514578227618075345072861079163292135951950148959751872027513876201763068516809,
  18492635226030395832454809298343580155601514498647084554999927277443066829155055849399016989289931897238886472277616809775639225355404542461784533961953874]

private def localReplay438_model : ClippedChartReplay 64 22 7 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,1,0]],![![true,true,true],![true,false,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay438_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4735143475807/5000000000000:ℚ),(574141506613/2500000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9722967182619/10000000000000:ℚ),(40182659451/312500000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(535330647669/500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay438_tree : ClippedChartTree 22 7 1 :=
  .split 1 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3250671649076012281227239620882587675997478568825085483512076595916830913129695788788282113945800295258917826250341586029406985830682066733323082464292010211131542730852001669217185011458893377961125117528269755138698535981950482476738130261360770 (-117000531592923729843/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243590426123745241128174265501618598438501811853211456798371658252370591000750664783881396118980434448463695387765097640991349216545387212109874691240188794022729849373255356556499338127305650666449939857894532964949815454696038212571894451745024 (-1867930548246215700333/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3109538174687148290056065051706605135259071161156977199006978850831285062533875033970022335868963689299758125157765299028337188698517418877378773670489726246625536516326986211635009923071385689033722152801465886932232311136405514323002287706472704 (-179073205544514261/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3192679614990080353635567430961275472436920863351711594446798940238909172633441764280129914053950839402796968523267475228229509512107449867061300406068403728662296695877708950967090633546591389238133887224408635444938811524039832742845136478273792 (-91930590880497717/25000000000000000:ℚ) true))

private theorem localReplay438_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay438_model.capPower j) (localReplay438_model.caps j) (309/100:ℚ) := by
  decide +kernel

private theorem localReplay438_support_checked : ∀ j,((localReplay438_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 22,((localReplay438_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay438_tree_checked : localReplay438_tree.check localReplay438_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed367Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay438_model.core.parameters p X localReplay438_model.core.orders localReplay438_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay438_model.core.signs i (localReplay438_model.core.orders i 0))
    (bank : ∀ j,(localReplay438_model.bank j).eval (chartPoint p X)≤(localReplay438_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay438_model.core.orders localReplay438_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay438_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay438_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay438_model,asRow,Row.eval]
    simp
  exact localReplay438_tree.sound ⟨hCore,localReplay438_cap_checked,bank⟩ ranges localReplay438_tree_checked

theorem exclude300Mixed367Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (367:Fin 409)).1 (representativePattern (367:Fin 409)).2) : False := by
  rw [show representativePattern (367:Fin 409)=(localReplay438_model.core.orders,localReplay438_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay438_model.core.parameters.k:ℝ) (localReplay438_model.core.parameters.A:ℝ)
      (localReplay438_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay438_model.core.orders localReplay438_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay438_model.core.orders localReplay438_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay438_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay438_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay438_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay438_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay438_model.core.parameters.firstTail:ℝ)+(localReplay438_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay438_model.core.signs i (localReplay438_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed367Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay439_supportWords : Array ℕ := #[799205837433693395490601370813048121039189530184097733251639866247736287238270034949938669556730958848051915278579340266488940092488214471688089808483041011979452781459712696558684208492489710063184409529510778197218682319014396670125240060586052895139740296062021678530522982195651969959180516172329256558689220214373044999351555982852165079262035282328146178907291221240908338654858750316415863217254391371805001,
  16522447808175385113509574]

private def localReplay439_model : ClippedChartReplay 64 17 4 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay439_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay439_tree : ClippedChartTree 17 4 1 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3225518648382483501671593450817396354488112743299036445828784405573491574048858265741549389635648169191487090459851221767700109021164592445845592970270605590675389009017125773518310988079521264337491027263444439568097207958459518136834187142394112 (-1857523274477621317167/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3129426699845125282817719455728769415271969092379165763165880598624338618397925292970841588480880212814973361106126973423381757201992235133993108370107322272799140640923319618143075670253506820094504346960526822832114885207019848881110948032807168 (-180218545784165372241/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3164499023180846882953749366117526816242643943528630103116144612725506648655851777824889534011567395308976831589942984363498346133346224384859612499639901591434460818697511038323914650314160077190576891922663924388313938518342621279810583981109506 (-455595766094507152593/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2791047602159839995357425525013905299412537070209580310215189448339856533721584931677949285682558052666901915689053035055264849970711521969719514590755870631101737564034810736292314325177006310302196351858500194422961587162332643776819855208681731 (-926012831365403017509/250000000000000000000:ℚ) true)))

private theorem localReplay439_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay439_model.capPower j) (localReplay439_model.caps j) (77/25:ℚ) := by
  decide +kernel

private theorem localReplay439_support_checked : ∀ j,((localReplay439_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 17,((localReplay439_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay439_tree_checked : localReplay439_tree.check localReplay439_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed372Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay439_model.core.parameters p X localReplay439_model.core.orders localReplay439_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay439_model.core.signs i (localReplay439_model.core.orders i 0))
    (bank : ∀ j,(localReplay439_model.bank j).eval (chartPoint p X)≤(localReplay439_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay439_model.core.orders localReplay439_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay439_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay439_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay439_model,asRow,Row.eval]
    simp
  exact localReplay439_tree.sound ⟨hCore,localReplay439_cap_checked,bank⟩ ranges localReplay439_tree_checked

theorem exclude300Mixed372Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (372:Fin 409)).1 (representativePattern (372:Fin 409)).2) : False := by
  rw [show representativePattern (372:Fin 409)=(localReplay439_model.core.orders,localReplay439_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay439_model.core.parameters.k:ℝ) (localReplay439_model.core.parameters.A:ℝ)
      (localReplay439_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay439_model.core.orders localReplay439_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay439_model.core.orders localReplay439_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay439_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay439_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay439_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay439_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay439_model.core.parameters.firstTail:ℝ)+(localReplay439_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay439_model.core.signs i (localReplay439_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed372Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay440_supportWords : Array ℕ := #[346224657754836172413467109519678136786562450618413476602625795153729098727858840161606500599961055614956004545177770827501058369322866983443131488194362568063120660749081274567411934025405942065706634190469793511558195325936196922469723248852538458106748664025336533571000447880703654623923935511652325408783903879330187900995572600493679787873484922749516776274938189914144473871174101450811694601123748561836373]

private def localReplay440_model : ClippedChartReplay 64 16 4 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay440_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay440_tree : ClippedChartTree 16 4 1 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3243297346051874934588488654123765322949990094884102149553412205261907429961834128665927134861038696809300307386467855418269692578367998585034210562825690657183858807477569494804964832223799182683417295674361461185786755356714858730282776262344960 (-23347021895161052109/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3148266523451942383685346391876694545137822051419200439103676185956463118432438009515109707952629760440913203269491988881824638049018341136785007975703051942712988940868106141316516811085282402559734578103268470441585350414613688019445230196097280 (-453258759294612132543/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3188428182756628914865759017497491516218995668722152771087335310130633625350705540406431796546578621502260470589115378194940081919992278704423880094238733349728292148473827477781658602137741204663164705519090434162190812565425283551517287801164034 (-183616345182892143/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2820577763624583696902665737710437376535477318894263456620149797213713707957863857380518869166169012276056712736543406832133085907036353896210646923215631196309486743189273999551830866607294838341601911901061575178249451954591469327383303363973379 (-1859937004211930930967/500000000000000000000:ℚ) true)))

private theorem localReplay440_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay440_model.capPower j) (localReplay440_model.caps j) (309/100:ℚ) := by
  decide +kernel

private theorem localReplay440_support_checked : ∀ j,((localReplay440_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 16,((localReplay440_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay440_tree_checked : localReplay440_tree.check localReplay440_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed372Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay440_model.core.parameters p X localReplay440_model.core.orders localReplay440_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay440_model.core.signs i (localReplay440_model.core.orders i 0))
    (bank : ∀ j,(localReplay440_model.bank j).eval (chartPoint p X)≤(localReplay440_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay440_model.core.orders localReplay440_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay440_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay440_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay440_model,asRow,Row.eval]
    simp
  exact localReplay440_tree.sound ⟨hCore,localReplay440_cap_checked,bank⟩ ranges localReplay440_tree_checked

theorem exclude300Mixed372Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (372:Fin 409)).1 (representativePattern (372:Fin 409)).2) : False := by
  rw [show representativePattern (372:Fin 409)=(localReplay440_model.core.orders,localReplay440_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay440_model.core.parameters.k:ℝ) (localReplay440_model.core.parameters.A:ℝ)
      (localReplay440_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay440_model.core.orders localReplay440_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay440_model.core.orders localReplay440_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay440_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay440_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay440_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay440_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay440_model.core.parameters.firstTail:ℝ)+(localReplay440_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay440_model.core.signs i (localReplay440_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed372Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay441_supportWords : Array ℕ := #[362408037588732464829771741684216620479870420202360639429471931076052161073357138453733666832498249457179209763294298867933932253526683978649941406245663355210838941309981874897699330386981275511505292225878541306897648230662148659210688519946844893402103798092060615175729661897465470670484823500046577181016206557488659253909545090229881369867716845870511073456556584131390018126765134112584185955612780813643852,
  324316666459945459058096564546868882962113514527385599763040290273169984506518597383232987069224518019012078012475050355379321971095767308055031971483520042826741953382859941004775589412457876454541791069839151138946587946955910664599119068832768737235557961451065642368354715213806292]

private def localReplay441_model : ClippedChartReplay 64 27 7 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay441_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1023010360911/2500000000000:ℚ),(-16655452717/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(47155923287/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(1023010360911/2500000000000:ℚ),(763178513483/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay441_tree : ClippedChartTree 27 7 1 :=
  .split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3223978441236213708108189278133642404585023449766352294484821092440072982707758073913461470220002997295375991609643641919634296992474451033112827903947366607079035605485397614319581180219986736336191086690079668187334029456549963501469275240141056 (-1856636279333326752939/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3194240920150765860076213471550018591484647026016101883916297423121351738865791292429665944611227606636335029490362491488555020959168724953704697999662544856175182260222699794259944742908317414314911154763802322491902444435418012241033260257583363 (-7358043602683847433/2000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3163287111557671153682167557002327415518642171730206081921330377506308733079416258440281977636223501536151377192203634662064481821486585866996022191143230468579971807930098408946789782022420114223690656952023463360217458960119731391699818067149058 (-91084261270566211737/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3195396231792056637722269204671919865298779301317009439173721481607829679197234196078911085044567988278761326806017791367827935051652180973848391383121219523704442789764210291146247471265957488586530911291860880769673926945482065636487376137355525 (-230022033515363035191/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2530111813881414405339655116041763566436403370088968405922408701177459061976063668281684842937781048919135595837763008424686814148361688490749011621501575105544140609181777138541818023079452606892418809919941251243346447687159140890390601111367811 (-229547217342587373/62500000000000000:ℚ) true))

private theorem localReplay441_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay441_model.capPower j) (localReplay441_model.caps j) (77/25:ℚ) := by
  decide +kernel

private theorem localReplay441_support_checked : ∀ j,((localReplay441_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 27,((localReplay441_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay441_tree_checked : localReplay441_tree.check localReplay441_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed373Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay441_model.core.parameters p X localReplay441_model.core.orders localReplay441_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay441_model.core.signs i (localReplay441_model.core.orders i 0))
    (bank : ∀ j,(localReplay441_model.bank j).eval (chartPoint p X)≤(localReplay441_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay441_model.core.orders localReplay441_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay441_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay441_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay441_model,asRow,Row.eval]
    simp
  exact localReplay441_tree.sound ⟨hCore,localReplay441_cap_checked,bank⟩ ranges localReplay441_tree_checked

theorem exclude300Mixed373Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (373:Fin 409)).1 (representativePattern (373:Fin 409)).2) : False := by
  rw [show representativePattern (373:Fin 409)=(localReplay441_model.core.orders,localReplay441_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay441_model.core.parameters.k:ℝ) (localReplay441_model.core.parameters.A:ℝ)
      (localReplay441_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay441_model.core.orders localReplay441_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay441_model.core.orders localReplay441_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay441_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay441_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay441_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay441_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay441_model.core.parameters.firstTail:ℝ)+(localReplay441_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay441_model.core.signs i (localReplay441_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed373Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay442_supportWords : Array ℕ := #[862954127381127916112216763819252268094205688803064144245531257973974291993800812833415339041065623714671687773496792651546104937843524236164986155135107861697576982793383366331844984363768650669094711277217938601472870695096688010676781408913635777079739749423808968303191004502145512143399537768523910398663489207382813698913444768335867756265495919955024464914790898591615187130116189133027394940670863464944170,
  4674424150735464930120223798518071983303016937723960603074813966915512186676069323016236463050675438486299263929486014170454622323284400518155983846831598165873269886733993119619929]

private def localReplay442_model : ClippedChartReplay 64 23 7 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![false,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay442_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(255167721661/625000000000:ℚ),(-1334728819909/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(233247023347/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(255167721661/625000000000:ℚ),(30430522519/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay442_tree : ClippedChartTree 23 7 1 :=
  .split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3241089946758346314336021148723825282171215531774913183211942143111587211776982795972796143909874434670391214178135303603400294116892291907908426588257710774255921022640785005633908254326038676559434909690623496707386564951217504192164362614874368 (-933245270132408751513/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3196623459010883457746570128375318661410382402825365881987245980227800942756729419617157315258111171874227058159619476435523626422812444533918869327089765009557332546180467669676409609500178798634820198804112257502594961262381220540247371049132290 (-115055186267293487967/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2554646668799470065794081920662381324701305389204847507159068494708831222267363222789149685608664633278549909161251313829588026793175213193294453597356452402462133216425691156745088640501017579120744663833468761479757225546908619122159916320678149 (-93502093878192152889/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2792180747862527123489792435204928446409519852455464913989277059166356703116914182854695709587811520975395306475276086601819356310375687903344265928854224100477412208117816637911771572174987968376837851337211234000634601978351327489345548180631681 (-92326093036219358529/25000000000000000000:ℚ) true))

private theorem localReplay442_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay442_model.capPower j) (localReplay442_model.caps j) (309/100:ℚ) := by
  decide +kernel

private theorem localReplay442_support_checked : ∀ j,((localReplay442_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 23,((localReplay442_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay442_tree_checked : localReplay442_tree.check localReplay442_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed373Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay442_model.core.parameters p X localReplay442_model.core.orders localReplay442_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay442_model.core.signs i (localReplay442_model.core.orders i 0))
    (bank : ∀ j,(localReplay442_model.bank j).eval (chartPoint p X)≤(localReplay442_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay442_model.core.orders localReplay442_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay442_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay442_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay442_model,asRow,Row.eval]
    simp
  exact localReplay442_tree.sound ⟨hCore,localReplay442_cap_checked,bank⟩ ranges localReplay442_tree_checked

theorem exclude300Mixed373Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (373:Fin 409)).1 (representativePattern (373:Fin 409)).2) : False := by
  rw [show representativePattern (373:Fin 409)=(localReplay442_model.core.orders,localReplay442_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay442_model.core.parameters.k:ℝ) (localReplay442_model.core.parameters.A:ℝ)
      (localReplay442_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay442_model.core.orders localReplay442_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay442_model.core.orders localReplay442_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay442_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay442_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay442_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay442_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay442_model.core.parameters.firstTail:ℝ)+(localReplay442_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay442_model.core.signs i (localReplay442_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed373Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (77/25:ℝ) ≤ p) (hb : p ≤ (31/10:ℝ)) (j : Fin 8)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![342,353,360,363,365,367,372,373] : Fin 8 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (309/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed342Ordinary77d25To309d100Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed342Ordinary309d100To31d10Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (309/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed353Ordinary77d25To309d100Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed353Ordinary309d100To31d10Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (309/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed360Ordinary77d25To309d100Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed360Ordinary309d100To31d10Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (309/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed363Ordinary77d25To309d100Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed363Ordinary309d100To31d10Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (309/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed365Ordinary77d25To309d100Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed365Ordinary309d100To31d10Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (309/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed367Ordinary77d25To309d100Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed367Ordinary309d100To31d10Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (309/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed372Ordinary77d25To309d100Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed372Ordinary309d100To31d10Projection lo0.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (309/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed373Ordinary77d25To309d100Projection ha hi0 ordinary P state.negative chart
    exact exclude300Mixed373Ordinary309d100To31d10Projection lo0.le hb ordinary P state.negative chart

#print axioms solution
