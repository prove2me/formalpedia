-- Prove2me | Definitions.hex_84.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlopeEHolds
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlopeEHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:16:05.33727+00:00
-- url     : https://prove2.me/theorems/845daaf0-5fa9-5311-99aa-279b2531be2e
-- title:
--   Slope EHolds
-- statement:
--   Definitions and structural lemmas for Slope EHolds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlopeEHolds.lean

import Mathlib
import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_69.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MaxSlopeSumWeylAndDualWeylLatticesLeStatement
import Definitions.hex_72.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MaxSlopeDualSumWeylLatticesLeStatement
import Definitions.hex_94.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefGramSelfDualAfterFieldEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
namespace GlobalTheory.TestLat
end GlobalTheory.TestLat


