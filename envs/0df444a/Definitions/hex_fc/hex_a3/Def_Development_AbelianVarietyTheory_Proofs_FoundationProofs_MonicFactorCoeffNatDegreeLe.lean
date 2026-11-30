-- Prove2me | Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:29:22.172965+00:00
-- url     : https://prove2.me/theorems/fca392a6-a58c-43a3-a985-c7581b0b2938
-- title:
--   Monic Factor Coeff Nat Degree Le
-- statement:
--   Definitions and structural lemmas for Monic Factor Coeff Nat Degree Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MonicFactorCoeffNatDegreeLe.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.MonicFactorDegree
variable {κ : Type} [Field κ]
noncomputable def subst (D : ℕ) : Polynomial (Polynomial κ) →+* Polynomial (Polynomial κ) :=
  eval₂RingHom (mapRingHom (C : κ →+* Polynomial κ)) (C X * X ^ D)
end GlobalTheory.MonicFactorDegree


