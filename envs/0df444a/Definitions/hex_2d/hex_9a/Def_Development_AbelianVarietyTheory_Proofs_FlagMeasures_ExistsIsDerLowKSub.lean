-- Prove2me | Definitions.hex_2d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsDerLowKSub
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsDerLowKSub
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:39.664786+00:00
-- url     : https://prove2.me/theorems/2d9a44cb-3a1d-59bd-b928-ee854c5a8b1e
-- title:
--   Exists Is Der Low KSub
-- statement:
--   Definitions and structural lemmas for Exists Is Der Low KSub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsDerLowKSub.lean

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothCompactSupportFixLowestKType
import Definitions.hex_e7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsDer
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContDiffFderivMul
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
namespace GlobalTheory.DerEx
end GlobalTheory.DerEx


