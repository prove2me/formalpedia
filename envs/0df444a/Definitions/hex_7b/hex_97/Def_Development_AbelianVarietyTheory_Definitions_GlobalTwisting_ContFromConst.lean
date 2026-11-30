-- Prove2me | Definitions.hex_7b.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ContFromConst
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ContFromConst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:50.406213+00:00
-- url     : https://prove2.me/theorems/7b97eedf-94ef-5c11-b3ed-5c18ceb2fcfa
-- title:
--   Cont From Const
-- statement:
--   Definitions and structural lemmas for Cont From Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ContFromConst.lean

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
open scoped NNReal
namespace GlobalTheory.EisGen
variable {G : Type} [TopologicalSpace G]
def LocReg (ht : G → ℝ≥0) (Ei : ℂ → G → ℂ) : Prop :=
  ∀ s₀ : ℂ, ∃ (k : ℕ) (r : ℝ) (H : ℂ → G → ℂ), 0 < r ∧
    (∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → ∀ g, H s g = (s - s₀) ^ k * Ei s g) ∧
    (∀ g, DifferentiableOn ℂ (fun s => H s g) (Metric.ball s₀ r)) ∧
    ContinuousOn (fun x : ℂ × G => H x.1 x.2) (Metric.ball s₀ r ×ˢ Set.univ) ∧
    ∃ (C : ℝ) (N : ℕ), ∀ s ∈ Metric.ball s₀ r, ∀ g, ‖H s g‖ ≤ C * (ht g : ℝ) ^ N
def ContFrom (ht : G → ℝ≥0) (σ₀ : ℝ) (e : ℂ → G → ℂ) : Prop :=
  ∃ Ei : ℂ → G → ℂ, (∀ s : ℂ, σ₀ < s.re → ∀ g, Ei s g = e s g) ∧ LocReg ht Ei
variable (E : Type) [Field E] (n : ℕ) in

def diagCols : Matrix (Fin (n + n)) (Fin n) E :=
  (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) E) (1 : Matrix (Fin n) (Fin n) E)).submatrix finSumFinEquiv.symm id
end GlobalTheory.EisGen
end


