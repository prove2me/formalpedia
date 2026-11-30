-- Prove2me | Definitions.hex_cc.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsTopDensityChart
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsTopDensityChart
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:58.161132+00:00
-- url     : https://prove2.me/theorems/ccb201d2-6615-567d-a5b9-02a603f738d8
-- title:
--   Statements Top Density Chart
-- statement:
--   Definitions and structural lemmas for Statements Top Density Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsTopDensityChart.lean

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
open ExtInhabitants
def TopDensityChart.Statement : Prop :=
  ∀ (D : ℕ) (U : Type) [TopologicalSpace U] (A : FinHolAtlas D U)
    (L₂ L : HolLineBundle A) (m : ℕ) (ψ : Fin A.n → U → ℝ) (G : Fin A.n → U → ℂ),
    (∀ k l, ∀ x ∈ (A.chart k).source ∩ (A.chart l).source,
      ψ k x = ψ l x + Real.log (‖L₂.g k l x * L.g k l x ^ m‖ ^ 2)) →
    (∀ k l, ∀ x ∈ (A.chart k).source ∩ (A.chart l).source,
      G k x = jac A k l x * L₂.g k l x * L.g k l x ^ m * G l x) →
    ∀ (c : Fin A.n) (B : Set (Fin D → ℂ)), MeasurableSet B → B ⊆ (A.chart c).target →
      ∫⁻ y in B, ENNReal.ofReal (2 ^ D * ‖G c ((A.chart c).symm y)‖ ^ 2 *
        Real.exp (-ψ c ((A.chart c).symm y))) ≤ topNormSq A ψ G
end
end GroundTheory.Heights₂.Heights.EffectiveHS


