-- Prove2me | Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:17:23.639027+00:00
-- url     : https://prove2.me/theorems/3650bd0a-2687-48aa-8a89-711205c0211d
-- title:
--   Loc Stab
-- statement:
--   Definitions and structural lemmas for Loc Stab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/LocStab.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
namespace UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
end UpperTheory.HF.LocStab


