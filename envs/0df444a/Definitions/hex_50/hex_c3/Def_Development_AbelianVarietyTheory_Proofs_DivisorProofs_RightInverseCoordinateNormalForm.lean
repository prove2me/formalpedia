-- Prove2me | Definitions.hex_50.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInverseCoordinateNormalForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInverseCoordinateNormalForm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:23:50.286517+00:00
-- url     : https://prove2.me/theorems/50c34544-53ce-402f-880e-06f1fd6461c4
-- title:
--   Right Inverse Coordinate Normal Form
-- statement:
--   Definitions and structural lemmas for Right Inverse Coordinate Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInverseCoordinateNormalForm.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
namespace GlobalTheory.RightInvCompl
noncomputable def splitEquiv {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (s : W →ₗ[K] V) (h : ∀ w, f (s w) = w) :
    V ≃ₗ[K] (LinearMap.ker f × W) where
  toFun v := (⟨v - s (f v), by simp [h]⟩, f v)
  invFun p := p.1.1 + s p.2
  map_add' x y := by
    ext
    · simp; abel
    · simp
  map_smul' a x := by
    ext
    · simp [smul_sub]
    · simp
  left_inv v := by simp
  right_inv p := by
    have hp : f p.1.1 = 0 := p.1.2
    ext
    · simp [h, hp]
    · simp [h, hp]
end GlobalTheory.RightInvCompl


