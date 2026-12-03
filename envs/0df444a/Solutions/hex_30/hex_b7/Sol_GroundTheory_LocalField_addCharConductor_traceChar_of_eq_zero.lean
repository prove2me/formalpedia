-- Prove2me | solution 1 for GroundTheory.LocalField.addCharConductor_traceChar_of_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:35.647699+00:00
-- url     : https://prove2.me/submissions/80fd0ba9-953f-4432-ab8f-e46e2fd70907

import Mathlib
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_a9.hex_b5.Def_GroundTheory_LocalFields_LocalFourierExistence
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Theorems.hex_ca.hex_66.Thm_GroundTheory_LocalField_addCharConductor_traceChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open scoped nonZeroDivisors
attribute [local instance high] FaithfulSMul.to_isTorsionFree
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [ValuativeRel K] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]
variable [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K L]
variable {ψ : AddChar K Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ hψ1
variable [Algebra.IsSeparable K L]
namespace GroundTheory.LocalField
theorem _root_.solution (h0 : addCharConductor ψ = 0) :
    addCharConductor (traceChar L ψ) = -(differentExponent K L : ℤ) := by
  rw [addCharConductor_traceChar hψ hψ1, h0, mul_zero, zero_sub]
end GroundTheory.LocalField
