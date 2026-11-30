-- Prove2me | Definitions.hex_45.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtBergman
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtBergman
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:42:24.256513+00:00
-- url     : https://prove2.me/theorems/4502e6f5-6add-5549-b097-4f1a938e49e9
-- title:
--   Statements Ext Bergman
-- statement:
--   Definitions and structural lemmas for Statements Ext Bergman, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsExtBergman.lean

import Mathlib
import Definitions.hex_33.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_ObjectsExtDelta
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
open scoped ENNReal ComplexConjugate
noncomputable section
def BergmanProj.Statement : Prop :=
  ∀ (D : ℕ) (U : Type) [TopologicalSpace U] [T2Space U] (A : FinHolAtlas D U)
    (L₂ L : HolLineBundle A) (m : ℕ) (ψ : Fin A.n → U → ℝ) (F₀ : Fin A.n → U → ℂ),
    (∀ k, ContinuousOn (ψ k ∘ (A.chart k).symm) (A.chart k).target) →
    (∀ k l, ∀ x ∈ (A.chart k).source ∩ (A.chart l).source,
      ψ k x = ψ l x + Real.log (‖L₂.g k l x * L.g k l x ^ m‖ ^ 2)) →
    (∀ k, ContinuousOn (F₀ k ∘ (A.chart k).symm) (A.chart k).target) →
    (∀ k l, ∀ x ∈ (A.chart k).source ∩ (A.chart l).source,
      F₀ k x = jac A k l x * L₂.g k l x * L.g k l x ^ m * F₀ l x) →
    topNormSq A ψ F₀ < ⊤ →
    ∃ F ∈ topSections A L₂ L m, topNormSq A ψ F < ⊤ ∧
      ∀ G ∈ topSections A L₂ L m, topNormSq A ψ G < ⊤ → chartInner A ψ (F₀ - F) G = 0
end
end GroundTheory.Heights₂.Heights.EffectiveHS


