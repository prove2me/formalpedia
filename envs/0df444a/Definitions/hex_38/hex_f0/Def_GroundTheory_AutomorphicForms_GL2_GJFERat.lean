-- Prove2me | Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat
-- name    : GroundTheory_AutomorphicForms_GL2_GJFERat
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:16:55.050646+00:00
-- url     : https://prove2.me/theorems/38f045a0-8cea-5d72-9120-3caf2ebe050c
-- title:
--   GJFERat
-- statement:
--   Definitions and structural lemmas for GJFERat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFERat.lean

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace GodementJacquet
open Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (F) in

def RatFE (γ : RatFunc ℂ) (a b : ℂ → ℂ) : Prop :=
  ∃ (R : RatFunc ℂ) (s₁ : ℝ), (∀ s : ℂ, s₁ < s.re → a s = R.eval (RingHom.id ℂ) (qs F s)) ∧
    ∀ s : ℂ, s.re < -s₁ → b s = (γ * R).eval (RingHom.id ℂ) (qs F s)
namespace RatFE
variable {γ γ' γ₁ γ₂ : RatFunc ℂ} {a b a₁ a₂ b₁ b₂ : ℂ → ℂ}
end RatFE
end GodementJacquet
end GroundTheory.Automorphic


