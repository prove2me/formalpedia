-- Prove2me | Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:58:59.645466+00:00
-- url     : https://prove2.me/theorems/f77b49fb-f79c-5ced-b07b-176987c0412e
-- title:
--   Statements Gram Chi Derivative
-- statement:
--   Definitions and structural lemmas for Statements Gram Chi Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsGramChiDerivative.lean

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CP
noncomputable section
def GramChiDerivative.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (A : FinHolAtlas D X) (L : HolLineBundle A) (W₀ W₁ : Weight L)
    (dV : SmoothVolume A) (n : ℕ) (V : Submodule ℂ (Fin A.n → X → ℂ)) [FiniteDimensional ℂ V],
    V ≤ L.sections n → ∀ (e : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ chiGram (W₀.lerp W₁ s) dV n (fun a ↦ (e a : Fin A.n → X → ℂ)))
        ((n : ℝ) / 2 * ∫ x, Weight.diff W₁ W₀ x * bergman (W₀.lerp W₁ t) dV V n x ∂dV.μ) t
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


