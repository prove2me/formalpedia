-- Prove2me | Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:40:31.08171+00:00
-- url     : https://prove2.me/theorems/50ec5fce-d8fe-5aec-a772-3267bf1b7b68
-- title:
--   PFlag Int Mu One Det
-- statement:
--   Definitions and structural lemmas for PFlag Int Mu One Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace FlagIntMuOne
open Matrix Finset
def invFactMat (j m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun r k => if (k : ℕ) ≤ j + r then (((j + r - k : ℕ).factorial : ℚ))⁻¹ else 0
def flagMat (j m : ℕ) : Matrix (Fin (j + m)) (Fin (j + m)) ℚ :=
  Matrix.of fun i k =>
    if (i : ℕ) < j then (if (k : ℕ) = m + i then 1 else 0)
    else (if (k : ℕ) ≤ i then (((i - k : ℕ).factorial : ℚ))⁻¹ else 0)
def blockSwap (j m : ℕ) : Equiv.Perm (Fin (j + m)) := finAddFlip.trans (finCongr (Nat.add_comm m j))
end FlagIntMuOne
end GroundTheory.Heights₂.Heights.LowerBoundFree


