-- Prove2me | Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsBergmanComplete
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsBergmanComplete
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:59.36833+00:00
-- url     : https://prove2.me/theorems/a090f95f-b258-5e1c-9316-093c98ad62fd
-- title:
--   Statements Bergman Complete
-- statement:
--   Definitions and structural lemmas for Statements Bergman Complete, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsBergmanComplete.lean

import Mathlib
import Definitions.hex_dc.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExtDelta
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
def BergmanComplete.Statement : Prop :=
  ∀ (D : ℕ) (U : Type) [TopologicalSpace U] (A : FinHolAtlas D U)
    (L₂ L : HolLineBundle A) (m : ℕ) (ψ : Fin A.n → U → ℝ),
    (∀ k, ContinuousOn (ψ k ∘ (A.chart k).symm) (A.chart k).target) →
    (∀ k l, ∀ x ∈ (A.chart k).source ∩ (A.chart l).source,
      ψ k x = ψ l x + Real.log (‖L₂.g k l x * L.g k l x ^ m‖ ^ 2)) →
    ∀ G : ℕ → Fin A.n → U → ℂ, (∀ n, G n ∈ topSections A L₂ L m) →
    (∀ n, topNormSq A ψ (G n) < ⊤) →
    Tendsto (fun p : ℕ × ℕ => topNormSq A ψ (G p.1 - G p.2)) atTop (𝓝 0) →
    ∃ F ∈ topSections A L₂ L m, topNormSq A ψ F < ⊤ ∧
      Tendsto (fun n => topNormSq A ψ (G n - F)) atTop (𝓝 0)
end
end GroundTheory.Heights₂.Heights.EffectiveHS


