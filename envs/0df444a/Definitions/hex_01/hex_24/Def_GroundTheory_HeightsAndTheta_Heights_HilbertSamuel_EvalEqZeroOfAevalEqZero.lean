-- Prove2me | Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:53:59.700078+00:00
-- url     : https://prove2.me/theorems/0124adfc-897e-5cf9-8b75-473d7213dff3
-- title:
--   Eval Eq Zero Of Aeval Eq Zero
-- statement:
--   Definitions and structural lemmas for Eval Eq Zero Of Aeval Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
section Block
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end Block
section OneBlock
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
end OneBlock
section Volume
@[reducible] def chartedSpaceOfAtlas {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) :
    ChartedSpace (Fin e → ℂ) X where
  atlas := Set.range A.chart
  chartAt x := A.chart (Classical.choose (A.cover x))
  mem_chart_source x := Classical.choose_spec (A.cover x)
  chart_mem_atlas _ := ⟨_, rfl⟩
end Volume
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


