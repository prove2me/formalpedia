-- Prove2me | Definitions.hex_d1.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalRank
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobalRank
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:06:39.21464+00:00
-- url     : https://prove2.me/theorems/d1c26269-9023-4ab4-9de0-5169de26495b
-- title:
--   GJGlobal Rank
-- statement:
--   Definitions and structural lemmas for GJGlobal Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace GroundTheory.Automorphic
namespace GJGlobal
variable {K : Type*} [Field K] {n : ℕ}
noncomputable def unitsEquiv : GL (Fin n) K ≃ {ξ : Matrix (Fin n) (Fin n) K // IsUnit ξ.det} where
  toFun γ := ⟨γ, (isUnit_iff_isUnit_det _).1 γ.isUnit⟩
  invFun ξ := ((isUnit_iff_isUnit_det _).2 ξ.2).unit
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
end GJGlobal
end GroundTheory.Automorphic


