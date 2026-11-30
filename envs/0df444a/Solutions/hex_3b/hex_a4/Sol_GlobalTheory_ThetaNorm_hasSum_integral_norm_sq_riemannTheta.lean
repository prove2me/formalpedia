-- Prove2me | solution 1 for GlobalTheory.ThetaNorm.hasSum_integral_norm_sq_riemannTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:44:37.167263+00:00
-- url     : https://prove2.me/submissions/8097aca4-8376-48bb-820c-ceec1e861646

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_87.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UnfoldZn
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_12.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormSqRiemannThetaMulExpPeriodic
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Theorems.hex_e9.hex_bb.Thm_GlobalTheory_ThetaNorm_hasSum_norm_sq_of_summable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open scoped Real MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaNorm
namespace GlobalTheory.ThetaNorm
theorem _root_.solution {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsSiegel τ) (a b : Fin g → ℝ) (v : Fin g → ℂ) :
    HasSum (fun m => ‖riemannThetaTerm a b τ v m‖ ^ 2) (∫ x in Set.Icc (0 : Fin g → ℝ) 1,
      ‖riemannTheta a b τ (v + fun i => (x i : ℂ))‖ ^ 2) := by
  convert hasSum_norm_sq_of_summable (h.summable_norm_riemannThetaTerm a b v) using 4 with x
  rw [riemannTheta_add_ofReal_eq_tsum, norm_mul, Complex.norm_exp]
  simp [dotProduct]
end GlobalTheory.ThetaNorm
