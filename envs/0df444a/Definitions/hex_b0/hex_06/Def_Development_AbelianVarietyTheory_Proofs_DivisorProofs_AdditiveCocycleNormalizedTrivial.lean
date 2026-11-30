-- Prove2me | Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleNormalizedTrivial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleNormalizedTrivial
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:29:56.509714+00:00
-- url     : https://prove2.me/theorems/b0060ce7-4853-4a9a-a917-42b35568f650
-- title:
--   Additive Cocycle Normalized Trivial
-- statement:
--   Definitions and structural lemmas for Additive Cocycle Normalized Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveCocycleNormalizedTrivial.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_f1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceSymmetricFamilyStatement
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleZeroOfGeneratorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
namespace GlobalTheory.PeriodCocycle
end GlobalTheory.PeriodCocycle


