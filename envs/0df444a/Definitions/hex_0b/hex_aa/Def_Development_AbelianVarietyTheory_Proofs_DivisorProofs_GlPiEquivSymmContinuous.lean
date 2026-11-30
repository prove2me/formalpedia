-- Prove2me | Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:23:16.443446+00:00
-- url     : https://prove2.me/theorems/0baa2126-d046-5f24-83b1-683841608852
-- title:
--   Gl Pi Equiv Symm Continuous
-- statement:
--   Definitions and structural lemmas for Gl Pi Equiv Symm Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlPiEquivSymmContinuous.lean

import Mathlib
import Definitions.hex_37.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ShiftTw
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes
namespace GlobalTheory.LKRes
def matPiEquiv (S : Type) [CommRing S] (n k : ℕ) :
    Matrix (Fin n) (Fin n) (Fin k → S) ≃+* (Fin k → Matrix (Fin n) (Fin n) S) where
  toFun M i := (Pi.evalRingHom (fun _ : Fin k => S) i).mapMatrix M
  invFun N := Matrix.of fun a b i => N i a b
  left_inv M := by ext a b i; rfl
  right_inv N := by funext i; ext a b; rfl
  map_mul' M N := by funext i; exact map_mul ((Pi.evalRingHom (fun _ : Fin k => S) i).mapMatrix) M N
  map_add' M N := by funext i; exact map_add ((Pi.evalRingHom (fun _ : Fin k => S) i).mapMatrix) M N
def glPiEquiv {R S : Type} [CommRing R] [CommRing S] (d n : ℕ) (e : R ≃+* (Fin (d + 1) → S)) :
    GL (Fin n) R ≃* (Fin (d + 1) → GL (Fin n) S) :=
  (Units.mapEquiv (e.mapMatrix.trans (matPiEquiv S n (d + 1))).toMulEquiv).trans MulEquiv.piUnits
end GlobalTheory.LKRes
namespace GlobalTheory.LKRes
end GlobalTheory.LKRes


