-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameBound_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:54.473451+00:00
-- url     : https://prove2.me/submissions/4c3a46a7-35d5-49cf-abf8-61e692d8a640

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_82.hex_cf.Thm_UnitaryProducts_Corrector_summable_frameBound_majorant
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {w v : ℝ} (hw0 : 0 ≤ w) (hwv : w ≤ v) (hv : v < 2 * π) :
    frameBound w ≤ frameBound v :=
  (summable_frameBound_majorant hw0 (hwv.trans_lt hv)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hwv n) (frameCoeff_nonneg n))
    (summable_frameBound_majorant (hw0.trans hwv) hv)
end UnitaryProducts.Corrector
