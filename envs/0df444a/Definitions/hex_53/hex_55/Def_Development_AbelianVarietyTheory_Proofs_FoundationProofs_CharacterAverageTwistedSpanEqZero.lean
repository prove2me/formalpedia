-- Prove2me | Definitions.hex_53.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAverageTwistedSpanEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAverageTwistedSpanEqZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:43:06.868878+00:00
-- url     : https://prove2.me/theorems/5355c2a9-54b4-44c5-8b3e-9ce4cb927173
-- title:
--   Character Average Twisted Span Eq Zero
-- statement:
--   Definitions and structural lemmas for Character Average Twisted Span Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharacterAverageTwistedSpanEqZero.lean

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
namespace GlobalTheory.PsType
section AvgAux
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
end AvgAux
end GlobalTheory.PsType


