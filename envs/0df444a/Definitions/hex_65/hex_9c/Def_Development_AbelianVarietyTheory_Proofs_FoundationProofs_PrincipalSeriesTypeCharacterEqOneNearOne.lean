-- Prove2me | Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterEqOneNearOne
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterEqOneNearOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:02.934834+00:00
-- url     : https://prove2.me/theorems/659c8c41-a0d9-47b5-ad5e-41d54a11a07a
-- title:
--   Principal Series Type Character Eq One Near One
-- statement:
--   Definitions and structural lemmas for Principal Series Type Character Eq One Near One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeCharacterEqOneNearOne.lean

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTrivialOnUnitsModConductorUnitCharacterValuePr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
namespace GlobalTheory.PsType
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end
end GlobalTheory.PsType


