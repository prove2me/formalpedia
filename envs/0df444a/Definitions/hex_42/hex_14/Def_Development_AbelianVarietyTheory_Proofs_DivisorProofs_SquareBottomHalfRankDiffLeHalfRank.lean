-- Prove2me | Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomHalfRankDiffLeHalfRank
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomHalfRankDiffLeHalfRank
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:40:31.353216+00:00
-- url     : https://prove2.me/theorems/4214db0b-0c82-58b9-a76c-7dbcf50600a7
-- title:
--   Square Bottom Half Rank Diff Le Half Rank
-- statement:
--   Definitions and structural lemmas for Square Bottom Half Rank Diff Le Half Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareBottomHalfRankDiffLeHalfRank.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_aa.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeFunctionalEquationAbs_56207734e1ed91e8
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_f5.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
namespace GlobalTheory.LValNe
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
end GlobalTheory.LValNe
namespace GlobalTheory.LValNe
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
end GlobalTheory.LValNe
namespace GlobalTheory.SqTop
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
end GlobalTheory.SqTop


