-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.CommRing.neg_mul_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:07:04.284963+00:00
-- url     : https://prove2.me/submissions/88f3b69f-a876-417a-97f2-3763b6edeefe

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a b : R) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  have add_zero : ∀ x, K.add x K.zero = x := fun x => by rw [K.add_comm, K.zero_add]
  have neg_add : ∀ x, K.add (K.neg x) x = K.zero := fun x => by rw [K.add_comm, K.add_neg]
  have cancel : ∀ x y z, K.add x y = K.add x z → y = z := by
    intro x y z h
    calc y = K.add K.zero y := (K.zero_add y).symm
      _ = K.add (K.add (K.neg x) x) y := by rw [neg_add]
      _ = K.add (K.neg x) (K.add x y) := K.add_assoc _ _ _
      _ = K.add (K.neg x) (K.add x z) := by rw [h]
      _ = K.add (K.add (K.neg x) x) z := (K.add_assoc _ _ _).symm
      _ = K.add K.zero z := by rw [neg_add]
      _ = z := K.zero_add z
  have mz : ∀ x, K.mul x K.zero = K.zero := by
    intro x
    have h : K.add (K.mul x K.zero) (K.mul x K.zero) = K.add (K.mul x K.zero) K.zero := by
      rw [← K.mul_add, K.zero_add, add_zero]
    exact cancel _ _ _ h
  have mul_neg : ∀ x y, K.mul x (K.neg y) = K.neg (K.mul x y) := by
    intro x y
    apply cancel (K.mul x y)
    rw [K.add_neg, ← K.mul_add, K.add_neg, mz]
  have neg_mul : ∀ x y, K.mul (K.neg x) y = K.neg (K.mul x y) := by
    intro x y
    rw [K.mul_comm, mul_neg, K.mul_comm]
  have neg_neg : ∀ x, K.neg (K.neg x) = x := by
    intro x
    apply cancel (K.neg x)
    rw [K.add_neg, neg_add]
  rw [neg_mul, mul_neg, neg_neg]
