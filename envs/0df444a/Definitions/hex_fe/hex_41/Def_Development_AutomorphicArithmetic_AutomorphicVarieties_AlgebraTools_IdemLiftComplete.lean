-- Prove2me | Definitions.hex_fe.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IdemLiftComplete
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IdemLiftComplete
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:57.200026+00:00
-- url     : https://prove2.me/theorems/fe41b98f-851f-47c7-8e10-32f3da900d46
-- title:
--   Idem Lift Complete
-- statement:
--   Definitions and structural lemmas for Idem Lift Complete, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IdemLiftComplete.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct
namespace UpperTheory.V.AlgebraTools
noncomputable def ilcP (B : Type) [CommRing B] : ℕ → B[X]
  | 0 => X
  | k + 1 => 3 * ilcP B k ^ 2 - 2 * ilcP B k ^ 3
end UpperTheory.V.AlgebraTools


