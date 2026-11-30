-- Prove2me | Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFamConstLevelOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFamConstLevelOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:11:58.213306+00:00
-- url     : https://prove2.me/theorems/5954c236-6fb7-4075-ac94-a2f0bcb4d729
-- title:
--   Is Fam Const Level One
-- statement:
--   Definitions and structural lemmas for Is Fam Const Level One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFamConstLevelOne.lean

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF IsTauOf)
open ModularForm (E₄ E₆)
namespace GlobalTheory.QFam
end GlobalTheory.QFam


