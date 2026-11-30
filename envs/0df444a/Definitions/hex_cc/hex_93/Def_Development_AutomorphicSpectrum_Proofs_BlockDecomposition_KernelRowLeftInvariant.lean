-- Prove2me | Definitions.hex_cc.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowLeftInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowLeftInvariant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:22:27.835057+00:00
-- url     : https://prove2.me/theorems/cc93b101-ae4d-5b91-8e0d-1d50996c84ce
-- title:
--   Kernel Row Left Invariant
-- statement:
--   Definitions and structural lemmas for Kernel Row Left Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowLeftInvariant.lean

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
namespace GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def unitaryUnit {n : ℕ} (k : Matrix.unitaryGroup (Fin n) ℂ) : G n :=
  ⟨k.1, (k⁻¹).1,
    by have h : (k * k⁻¹).1 = 1 := by rw [mul_inv_cancel]; rfl
       exact h,
    by have h : (k⁻¹ * k).1 = 1 := by rw [inv_mul_cancel]; rfl
       exact h⟩
end GlobalTheory.CompanionTheory.KerFc


