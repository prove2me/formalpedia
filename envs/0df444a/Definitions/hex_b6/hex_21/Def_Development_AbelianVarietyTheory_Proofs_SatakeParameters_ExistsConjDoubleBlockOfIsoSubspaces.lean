-- Prove2me | Definitions.hex_b6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsConjDoubleBlockOfIsoSubspaces
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsConjDoubleBlockOfIsoSubspaces
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:09:23.161262+00:00
-- url     : https://prove2.me/theorems/b6214b26-5a2d-557e-9558-536fe3331dbf
-- title:
--   Exists Conj Double Block Of Iso Subspaces
-- statement:
--   Definitions and structural lemmas for Exists Conj Double Block Of Iso Subspaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsConjDoubleBlockOfIsoSubspaces.lean

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory.DoubleBlock
open Matrix
variable {k Γ : Type} [Field k] [Group Γ] {a : ℕ}
end GlobalTheory.DoubleBlock


