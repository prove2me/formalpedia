-- Prove2me | Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockIntertwinerCommutesUnitaryAndExtends
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockIntertwinerCommutesUnitaryAndExtends
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:05:08.904831+00:00
-- url     : https://prove2.me/theorems/cccf7db0-e842-5551-893b-292cbd7767a2
-- title:
--   Fock Intertwiner Commutes Unitary And Extends
-- statement:
--   Definitions and structural lemmas for Fock Intertwiner Commutes Unitary And Extends, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FockIntertwinerCommutesUnitaryAndExtends.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_1a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactCoverUnHcModuleFiniteDimIrreducible
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairKEquivariantOfLieAlgebraCompat
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExp
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
namespace GlobalTheory.FockExtGroup
end GlobalTheory.FockExtGroup


