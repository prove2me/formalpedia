-- Prove2me | Definitions.hex_49.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpenLeIsCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpenLeIsCompact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:44:11.518188+00:00
-- url     : https://prove2.me/theorems/49129250-b385-5299-866e-3e9710949786
-- title:
--   Rel Index Ne Zero Of Is Open Le Is Compact
-- statement:
--   Definitions and structural lemmas for Rel Index Ne Zero Of Is Open Le Is Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroOfIsOpenLeIsCompact.lean

import Mathlib
import Definitions.hex_a3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory
end GlobalTheory


