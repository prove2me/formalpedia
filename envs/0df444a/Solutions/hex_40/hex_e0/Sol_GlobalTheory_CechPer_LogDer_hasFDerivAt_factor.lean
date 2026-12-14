-- Prove2me | solution 1 for GlobalTheory.CechPer.LogDer.hasFDerivAt_factor
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:09:20.736318+00:00
-- url     : https://prove2.me/submissions/4c7467eb-4241-446c-8410-00a727dfad95

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_d5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularFderivConstantVectorUniformisedStatement
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOnOpenUniformisedSubalgebraRestrictStatement
import Definitions.hex_3e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertFrameLogDerivativeQuasiPeriodic
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.CechPer GlobalTheory.CechPer.LogDer
open Filter Topology
theorem solution {g : ℕ} (a b c : ℂ) (m z : Fin g → ℂ) :
    ∃ D : (Fin g → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun w : Fin g → ℂ => a * Complex.exp (b * (w ⬝ᵥ m) + c)) D z ∧
      ∀ v, D v = a * Complex.exp (b * (z ⬝ᵥ m) + c) * (b * (v ⬝ᵥ m)) := by
  let L : (Fin g → ℂ) →L[ℂ] ℂ := ∑ i, m i • ContinuousLinearMap.proj i
  have hL : ∀ v, L v = v ⬝ᵥ m := by
    intro v
    simp only [L, ContinuousLinearMap.coe_sum', _root_.Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
    exact _root_.Finset.sum_congr rfl fun i _ => _root_.mul_comm _ _
  have h1 : HasFDerivAt (fun w : Fin g → ℂ => w ⬝ᵥ m) L z := by
    rw [show (fun w : Fin g → ℂ => w ⬝ᵥ m) = ⇑L from funext fun w => (hL w).symm]
    exact L.hasFDerivAt
  have h2 := ((h1.const_mul b).add_const c).cexp.const_mul a
  refine ⟨_, h2, fun v => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hL]
  ring
