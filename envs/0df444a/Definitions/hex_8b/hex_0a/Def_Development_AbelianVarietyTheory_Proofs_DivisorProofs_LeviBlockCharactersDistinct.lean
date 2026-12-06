-- Prove2me | Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockCharactersDistinct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockCharactersDistinct
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:00:55.429764+00:00
-- url     : https://prove2.me/theorems/8b0a249e-eed0-58ef-bcfd-90a50ddfa482
-- title:
--   Levi Block Characters Distinct
-- statement:
--   Definitions and structural lemmas for Levi Block Characters Distinct, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviBlockCharactersDistinct.lean

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock GlobalTheory.SplitWeil
noncomputable section
namespace GlobalTheory.IndJacBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.IndJacBlock


