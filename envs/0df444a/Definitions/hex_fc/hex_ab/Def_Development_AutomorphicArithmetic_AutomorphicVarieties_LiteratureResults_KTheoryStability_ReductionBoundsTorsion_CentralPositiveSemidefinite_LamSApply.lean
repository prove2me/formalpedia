-- Prove2me | Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:22:33.990614+00:00
-- url     : https://prove2.me/theorems/fcabc46b-8027-58a3-9424-7cea26e18f41
-- title:
--   Lam SApply
-- statement:
--   Definitions and structural lemmas for Lam SApply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/LamSApply.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
namespace PositivityTheory.KB.CentralizerFixed
variable (L : Type) [Field L] [NumberField L]
open Classical in

def lamS : ({w : InfinitePlace L // w ≠ w₀} → ℝ) →ₗ[ℝ] (InfinitePlace L → ℝ) :=
  LinearMap.pi fun w => if h : w = w₀ then (-((mult (w₀ : InfinitePlace L) : ℝ))⁻¹) •
      ∑ w' : {w : InfinitePlace L // w ≠ w₀}, LinearMap.proj w'
    else ((mult w : ℝ))⁻¹ • LinearMap.proj (⟨w, h⟩ : {w : InfinitePlace L // w ≠ w₀})
end PositivityTheory.KB.CentralizerFixed
end


