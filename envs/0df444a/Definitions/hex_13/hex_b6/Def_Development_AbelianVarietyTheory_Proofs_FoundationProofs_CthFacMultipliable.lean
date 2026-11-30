-- Prove2me | Definitions.hex_13.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CthFacMultipliable
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CthFacMultipliable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:32:08.00656+00:00
-- url     : https://prove2.me/theorems/13b61f7f-db44-4ec4-b30f-39973396e7a3
-- title:
--   Cth Fac Multipliable
-- statement:
--   Definitions and structural lemmas for Cth Fac Multipliable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CthFacMultipliable.lean

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
noncomputable section
namespace GlobalTheory.Sieg.CthMult
def Good (f : ℕ → ℂ) : Prop := Summable (fun m => ‖f m - 1‖)
end GlobalTheory.Sieg.CthMult


