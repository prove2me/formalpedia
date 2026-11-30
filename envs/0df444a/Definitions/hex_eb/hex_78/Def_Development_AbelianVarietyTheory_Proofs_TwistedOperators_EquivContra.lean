-- Prove2me | Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:22:19.606051+00:00
-- url     : https://prove2.me/theorems/eb783e51-9d39-565f-99f7-76f8be462075
-- title:
--   Equiv Contra
-- statement:
--   Definitions and structural lemmas for Equiv Contra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EquivContra.lean

import Mathlib
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilTensorLiftConclusion
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexiveStatement
import Definitions.hex_26.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContraAdmissibleTraceStatement
import Definitions.hex_9e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyEquivOfSmoothTraceEqAdmissibleStatement
import Definitions.hex_3a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransposeInvariantOfConjInvariantDistributionGLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.OpTrace Matrix
namespace GlobalTheory.GelfandKazhdan
section General
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace G]
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsFiniteMeasureOnCompacts μ]
end General
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorLiftConclusion GlobalTheory.SplitFlip
end GlobalTheory.GelfandKazhdan


