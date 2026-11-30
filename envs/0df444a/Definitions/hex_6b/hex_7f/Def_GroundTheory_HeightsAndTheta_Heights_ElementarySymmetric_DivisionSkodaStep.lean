-- Prove2me | Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:27:35.592278+00:00
-- url     : https://prove2.me/theorems/6b7ff610-e8df-4367-bf27-2b7975cf79ee
-- title:
--   Division Skoda Step
-- statement:
--   Definitions and structural lemmas for Division Skoda Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/DivisionSkodaStep.lean

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
def skodaNormSq {D : ℕ} {U : Type} [TopologicalSpace U] (A : FinHolAtlas D U)
    (s : Fin D → Fin A.n → U → ℂ) (ψ : Fin A.n → U → ℝ) (t : ℝ) (F : Fin A.n → U → ℂ) : ℝ≥0∞ :=
  chartIntegral A fun j x =>
    ENNReal.ofReal (2 ^ D * ‖F j x‖ ^ 2 * (∑ i, ‖s i j x‖ ^ 2) ^ (-t) * Real.exp (-ψ j x))
def DivisionSkodaStep.Statement : Prop :=
  ∀ (D : ℕ) (X : EmbDatum D) (Z : ZeroDatum X) (φA : TwistWeight X.A X.L₂ X.L D) (j : ℕ) (t : ℝ),
    2 ≤ D → (D : ℝ) - 1 < t → t ≤ j →
    ∀ F ∈ topSections X.A X.L₂ X.L (D + (j + 1)),
      skodaNormSq X.A Z.s (fun a x => φA.φ a x + ((j : ℝ) - t) * fsWeight X.e a x) (t + 1) F < ⊤ →
      ∃ h : Fin D → Fin X.A.n → X.U → ℂ,
        (∀ i, h i ∈ topSections X.A X.L₂ X.L (D + j) ∧
          skodaNormSq X.A Z.s (fun a x => φA.φ a x + ((j : ℝ) - t) * fsWeight X.e a x) t (h i) < ⊤) ∧
        F = ∑ i, Z.s i * h i
end
end GroundTheory.Heights₂.Heights.EffectiveHS


