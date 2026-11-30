-- Prove2me | Definitions.hex_95.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsQuotientIntegrableFoldUnimodular
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsQuotientIntegrableFoldUnimodular
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T01:49:46.1029+00:00
-- url     : https://prove2.me/theorems/95d35999-e92e-5288-ac2f-1c46dfa498ed
-- title:
--   Exists Quotient Integrable Fold Unimodular
-- statement:
--   Definitions and structural lemmas for Exists Quotient Integrable Fold Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsQuotientIntegrableFoldUnimodular.lean

import Mathlib
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Grow GlobalTheory.Tw
open scoped ENNReal
namespace GlobalTheory.EvalAbs
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {R Γ : Subgroup G} {μR : Measure R} [μR.IsHaarMeasure] [μR.IsInvInvariant] {𝓡 : Set R} {𝓑 : Set G}
end
end GlobalTheory.EvalAbs


