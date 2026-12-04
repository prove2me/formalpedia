-- Prove2me | Definitions.hex_42.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DixmierMalliavinLie
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DixmierMalliavinLie
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T17:07:09.649157+00:00
-- url     : https://prove2.me/theorems/429c4047-83ef-52c4-b391-ab06046bf34a
-- title:
--   Dixmier Malliavin Lie
-- statement:
--   Definitions and structural lemmas for Dixmier Malliavin Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DixmierMalliavinLie.lean

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Topology ContDiff Manifold
namespace GlobalTheory.Published
def DixmierMalliavinLie : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
    ∀ V ∈ 𝓝 (1 : G), ∀ f : G → ℂ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f → HasCompactSupport f →
      ∃ (N : ℕ) (g h : Fin N → G → ℂ),
        (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (g i) ∧ HasCompactSupport (g i) ∧
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (h i) ∧ HasCompactSupport (h i) ∧
          tsupport (g i) ⊆ V ∧ tsupport (h i) ⊆ tsupport f) ∧
        ∀ y, f y = ∑ i, ∫ x, g i x * h i (x⁻¹ * y) ∂μ
example : LieGroup 𝓘(ℝ, ℝ) ∞ ℝˣ := inferInstance
end GlobalTheory.Published
end


