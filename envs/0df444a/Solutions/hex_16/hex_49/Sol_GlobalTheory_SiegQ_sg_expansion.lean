-- Prove2me | solution 1 for GlobalTheory.SiegQ.sg_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:19:58.684185+00:00
-- url     : https://prove2.me/submissions/6c2df795-ce68-4f20-9112-3576f093fd46

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Theorems.hex_01.hex_44.Thm_GlobalTheory_SiegQ_sg_expansion_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
open GlobalTheory GlobalTheory.SiegQ
variable {R : Subring ℂ}
namespace GlobalTheory.SiegQ
theorem _root_.solution : ∀ (c M a : ℕ), 0 < M → a < M → ∃ κ : ℚ, ∀ b : ℕ, admitted c ![(a : ℚ) / M, (b : ℚ) / M] → ∃ A : ℕ → ℂ, HasQ M (fun τ => sg c ![(a : ℚ) / M, (b : ℚ) / M] τ * ee (-(κ : ℂ) * (τ : ℂ))) A ∧ A 0 ≠ 0 ∧ (∀ n, A n ∈ IntermediateField.adjoin ℚ {ee (1 / (M : ℂ))}) ∧ (Nat.Coprime c M → ∀ n, A n ∈ Subring.closure {ee (1 / (M : ℂ))}) ∧ (b = 0 → ∀ n, ∃ k : ℤ, A n = k) := by
  intro c M a hM ha
  obtain ⟨k, hk⟩ := sg_expansion_int c M a hM ha
  refine ⟨(k : ℚ) / M, fun b hb => ?_⟩
  have e : (((k : ℚ) / M : ℚ) : ℂ) = (k : ℂ) / M := by push_cast; rfl
  rw [e]
  exact hk b hb
end GlobalTheory.SiegQ
