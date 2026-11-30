-- Prove2me | Definitions.hex_ea.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberDeformationExtendsAway
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberDeformationExtendsAway
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:41:39.83416+00:00
-- url     : https://prove2.me/theorems/ea06844f-2cc2-4cca-b4c0-d11c9a8015db
-- title:
--   Dual Number Deformation Extends Away
-- statement:
--   Definitions and structural lemmas for Dual Number Deformation Extends Away, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberDeformationExtendsAway.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory
def dualNumberRingHomMap {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') :
    DualNumber S →+* DualNumber S' where
  toFun x := TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, mul_comm] <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
end GlobalTheory


