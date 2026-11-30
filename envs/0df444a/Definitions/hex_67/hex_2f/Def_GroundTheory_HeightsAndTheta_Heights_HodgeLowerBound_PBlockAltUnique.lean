-- Prove2me | Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:27.550193+00:00
-- url     : https://prove2.me/theorems/672fa2fe-dbaa-5071-86b3-5a43804d2011
-- title:
--   PBlock Alt Unique
-- statement:
--   Definitions and structural lemmas for PBlock Alt Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
namespace BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [Fintype Ψ] [DecidableEq Ψ] in

def matchIndex (hj : j ≤ N) (b : Ψ × Fin N →₀ ℕ) (τ : Ψ) (i : Fin N) : Fin N :=
  ⟨if (i : ℕ) < j then j - 1 - b (τ, i) else N - 1 - b (τ, i), by
    have := i.isLt
    split_ifs <;> omega⟩
end BlockAltUnique
end GroundTheory.Heights₂.Heights.LowerBoundFree


