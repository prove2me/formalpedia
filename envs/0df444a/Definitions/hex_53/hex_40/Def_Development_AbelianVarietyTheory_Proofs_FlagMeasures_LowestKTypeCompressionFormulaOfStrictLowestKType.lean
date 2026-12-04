-- Prove2me | Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeCompressionFormulaOfStrictLowestKType
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeCompressionFormulaOfStrictLowestKType
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T14:25:29.04868+00:00
-- url     : https://prove2.me/theorems/53402e2a-5e96-5c29-a289-26db158568ae
-- title:
--   Lowest KType Compression Formula Of Strict Lowest KType
-- statement:
--   Definitions and structural lemmas for Lowest KType Compression Formula Of Strict Lowest KType, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestKTypeCompressionFormulaOfStrictLowestKType.lean

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyUJ
import Definitions.hex_61.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightDerivativeSumZero
import Definitions.hex_fc.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBound
import Definitions.hex_84.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightEventuallyZero
import Definitions.hex_73.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeAnalytic
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeMultiplicityOneLargeGaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Jet.FormGapFree
open GlobalTheory.Jet.FormGap GlobalTheory.Dec.FormF GlobalTheory.Dec.PsiEig Filter Topology
end GlobalTheory.Jet.FormGapFree


