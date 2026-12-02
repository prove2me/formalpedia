-- Prove2me | solution 1 for QuantumState.hasDerivAt_reTrace_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:48.090039+00:00
-- url     : https://prove2.me/submissions/4b65a68d-4c3e-41f3-8750-038468cf0c00

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv

set_option autoImplicit true
open QuantumState
universe v
variable {ℋ : Type v} [Qudit ℋ]
namespace QuantumState
theorem _root_.solution {F : ℝ → B ℋ} {F' : B ℋ}
    {α₀ : ℝ} (ρ : B ℋ)
    (hF : HasDerivAt F F' α₀) :
    HasDerivAt (fun α =>
      (Tr ((ρ * F α : B ℋ) : L ℋ)).re)
      ((Tr ((ρ * F' : B ℋ) : L ℋ)).re) α₀ := by
  have hcomp := (reTraceMulLeft ρ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt α₀ hF
  rw [hasDerivAt_iff_tendsto_slope_zero] at hcomp ⊢
  simpa [reTraceMulLeft, LinearMap.coe_toContinuousLinearMap, smul_eq_mul] using hcomp
end QuantumState
