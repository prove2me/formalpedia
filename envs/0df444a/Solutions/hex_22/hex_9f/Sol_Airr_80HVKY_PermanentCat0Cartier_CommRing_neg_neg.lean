-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.CommRing.neg_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:55:01.063638+00:00
-- url     : https://prove2.me/submissions/d57f1b7a-fd45-4508-a017-4cf111b6472a

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a : R) : K.neg (K.neg a) = a := by
  have addz : ∀ x : R, K.add x K.zero = x := fun x => by rw [K.add_comm]; exact K.zero_add x
  have negl : ∀ x : R, K.add (K.neg x) x = K.zero := fun x => by rw [K.add_comm]; exact K.add_neg x
  have cancel : ∀ x : R, K.add x x = x → x = K.zero := fun x h => by
    have := congrArg (fun y => K.add y (K.neg x)) h
    simp only [K.add_assoc, K.add_neg, addz] at this
    exact this
  calc K.neg (K.neg a) = K.add (K.neg (K.neg a)) (K.add (K.neg a) a) := by rw [negl, addz]
    _ = K.add (K.add (K.neg (K.neg a)) (K.neg a)) a := by rw [K.add_assoc]
    _ = a := by rw [negl, K.zero_add]
