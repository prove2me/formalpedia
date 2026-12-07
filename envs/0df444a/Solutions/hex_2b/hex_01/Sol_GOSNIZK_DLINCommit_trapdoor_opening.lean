-- Prove2me | solution 1 for GOSNIZK.DLINCommit.trapdoor_opening
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:05:56.173759+00:00
-- url     : https://prove2.me/submissions/8219f990-5837-4780-b01d-17294bc5a533

import Mathlib
import Definitions.hex_85.hex_95.Def_GOSNIZK_DLINCommit_Properties

set_option autoImplicit false

namespace GOSLib
open GOSNIZK.DLINCommit

variable {G GT : Type*} [CommGroup G] [Fintype G] [CommGroup GT] [Fintype GT]

lemma pow_val_add (S : DLINSetup G GT) (x : G) (a b : ZMod S.p) :
    x ^ a.val * x ^ b.val = x ^ (a + b).val := by
  have h : x ^ ((a.val + b.val) % S.p) = x ^ (a.val + b.val) := by
    have := pow_mod_card x (a.val + b.val); rwa [S.card_G] at this
  rw [ZMod.val_add, h, pow_add]

lemma pow_val_mul (S : DLINSetup G GT) (x : G) (a b : ZMod S.p) :
    (x ^ a.val) ^ b.val = x ^ (a * b).val := by
  have h : x ^ ((a.val * b.val) % S.p) = x ^ (a.val * b.val) := by
    have := pow_mod_card x (a.val * b.val); rwa [S.card_G] at this
  rw [ZMod.val_mul, h, pow_mul]

lemma pow_val_add' (S : DLINSetup G GT) (x y : G) (a b : ZMod S.p) :
    y * x ^ a.val * x ^ b.val = y * x ^ (a + b).val := by
  rw [mul_assoc, pow_val_add]

lemma trapdoor (S : DLINSetup G GT) (ck : CommitKey G) (ru sv : ZMod S.p)
    (hck : S.IsHidingKey ck (ru, sv)) (m r s m' : ZMod S.p) :
    S.com ck m r s = S.com ck m' (r - (m' - m) * ru) (s - (m' - m) * sv) := by
  obtain ⟨x, y, _, _, rfl⟩ := hck
  simp only [DLINSetup.com, DLINSetup.hidingKey, pow_val_mul S, pow_val_add S, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> (congr 2; ring)

end GOSLib

open GOSNIZK.DLINCommit in
theorem solution {G GT : Type*} [CommGroup G] [Fintype G] [CommGroup GT] [Fintype GT]
    (S : DLINSetup G GT) (ck : CommitKey G) (ru sv : ZMod S.p)
    (hck : S.IsHidingKey ck (ru, sv)) (m r s m' : ZMod S.p) :
    S.com ck m r s = S.com ck m' (r - (m' - m) * ru) (s - (m' - m) * sv) :=
  GOSLib.trapdoor S ck ru sv hck m r s m'
