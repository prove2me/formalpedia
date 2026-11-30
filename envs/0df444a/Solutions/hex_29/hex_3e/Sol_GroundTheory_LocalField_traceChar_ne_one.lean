-- Prove2me | solution 1 for GroundTheory.LocalField.traceChar_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:42:44.072866+00:00
-- url     : https://prove2.me/submissions/327b5f16-3bd3-431e-b035-d3cd8bd294e3

import Mathlib
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_a9.hex_b5.Def_GroundTheory_LocalFields_LocalFourierExistence
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Theorems.hex_80.hex_71.Thm_GroundTheory_LocalField_isTrivialOn_traceChar_iff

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
theorem _root_.solution : traceChar L ψ ≠ 1 := by
  intro h
  have ht : IsTrivialOn (traceChar L ψ)
      ((ramificationIndex K L : ℤ) * addCharConductor ψ - differentExponent K L - 1) := by
    rw [h]
    intro x _
    exact AddChar.one_apply x
  have := (isTrivialOn_traceChar_iff hψ hψ1 _).mp ht
  linarith
end GroundTheory.LocalField
