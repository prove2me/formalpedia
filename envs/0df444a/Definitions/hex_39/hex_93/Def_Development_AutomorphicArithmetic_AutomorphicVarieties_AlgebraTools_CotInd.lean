-- Prove2me | Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:38:47.065686+00:00
-- url     : https://prove2.me/theorems/39935824-a3d0-4ab1-a7d1-ad153ccb5fb2
-- title:
--   Cot Ind
-- statement:
--   Definitions and structural lemmas for Cot Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CotInd.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
namespace UpperTheory.V.AlgebraTools
structure CotInd (R : Type) [CommRing R] [IsLocalRing R] {κ : Type} [Fintype κ] (x : κ → R) : Prop where
  mem : ∀ k, x k ∈ maximalIdeal R
  indep : ∀ a : κ → R, ∑ k, a k * x k ∈ maximalIdeal R ^ 2 → ∀ k, a k ∈ maximalIdeal R
end UpperTheory.V.AlgebraTools


