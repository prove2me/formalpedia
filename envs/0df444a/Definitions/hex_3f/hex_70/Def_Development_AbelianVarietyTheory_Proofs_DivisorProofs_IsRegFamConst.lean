-- Prove2me | Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:52.315126+00:00
-- url     : https://prove2.me/theorems/3f708598-aca7-5c10-a2eb-69f1b0356995
-- title:
--   Is Reg Fam Const
-- statement:
--   Definitions and structural lemmas for Is Reg Fam Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegFamConst.lean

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
namespace GlobalTheory.CuspDbl
open Metric
def IsRegFam {Y : Type} [TopologicalSpace Y] (ht : Y → ℝ) (s₀ : ℂ) (Ez : ℂ → Y → Y → ℂ) : Prop :=
  ∀ s₁ : ℂ, ∃ (k : ℕ) (r C : ℝ) (N : ℕ) (Hf : ℂ → Y → Y → ℂ), 0 < r ∧ (s₁ = s₀ → k = 0) ∧
    (∀ s ∈ ball s₁ r, (s ≠ s₁ ∨ k = 0) → ∀ h h', Hf s h h' = (s - s₁) ^ k * Ez s h h') ∧
    (∀ h h', DifferentiableOn ℂ (Hf · h h') (ball s₁ r)) ∧
    (∀ s ∈ ball s₁ r, Continuous fun x : Y × Y => Hf s x.1 x.2) ∧
    ∀ s ∈ ball s₁ r, ∀ h h', ‖Hf s h h'‖ ≤ C * (ht h * ht h') ^ N
end GlobalTheory.CuspDbl
end


