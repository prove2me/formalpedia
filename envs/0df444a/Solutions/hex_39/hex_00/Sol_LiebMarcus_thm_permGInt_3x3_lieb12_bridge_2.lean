-- Prove2me | solution 2 for LiebMarcus.thm_permGInt_3x3_lieb12_bridge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:43:35.342252+00:00
-- url     : https://prove2.me/submissions/ed0b31a4-4fc3-481c-9f23-7698c83307c4

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (D : Int) (b1 b2 c : GInt) :
    let zD : GInt := ⟨D, 0⟩
    let H : List (List GInt) :=
      [ [zD, GInt.conj b1, GInt.conj b2],
        [b1, zD, c],
        [b2, GInt.conj c, zD] ]
    let C : List (List GInt) :=
      [ [zD, c],
        [GInt.conj c, zD] ]
    (permGInt H).re - D * (permGInt C).re =
      D * (b1.normSq + b2.normSq) + 2 * (GInt.mul (GInt.mul (GInt.conj b1) b2) c).re := by
  intro zD H C
  dsimp only [H, C, zD, permGInt, permGIntFuel, permGIntLoop, removeCol, dropIdx,
              GInt.add, GInt.mul, GInt.conj, GInt.normSq, List.length]
  simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.zero_add,
             Int.mul_one, Int.mul_neg, Int.neg_mul]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.neg_add, Int.neg_neg, Int.mul_neg, Int.neg_mul]
  have d1 : b1.re * (b1.re * D) = D * (b1.re * b1.re) := by
    rw [Int.mul_comm b1.re (b1.re * D), Int.mul_comm b1.re D, Int.mul_assoc]
  have d2 : b1.im * (b1.im * D) = D * (b1.im * b1.im) := by
    rw [Int.mul_comm b1.im (b1.im * D), Int.mul_comm b1.im D, Int.mul_assoc]
  have d3 : b2.re * (D * b2.re) = D * (b2.re * b2.re) := Int.mul_left_comm b2.re D b2.re
  have d4 : b2.im * (D * b2.im) = D * (b2.im * b2.im) := Int.mul_left_comm b2.im D b2.im
  have c5 : b1.re * (c.re * b2.re) = b1.re * b2.re * c.re := by rw [Int.mul_comm c.re b2.re, ← Int.mul_assoc]
  have c6 : b1.re * (c.im * b2.im) = b1.re * b2.im * c.im := by rw [Int.mul_comm c.im b2.im, ← Int.mul_assoc]
  have c7 : b1.im * (c.re * b2.im) = b1.im * b2.im * c.re := by rw [Int.mul_comm c.re b2.im, ← Int.mul_assoc]
  have c8 : b1.im * (c.im * b2.re) = b1.im * b2.re * c.im := by rw [Int.mul_comm c.im b2.re, ← Int.mul_assoc]
  have c9 : b2.re * (b1.re * c.re) = b1.re * b2.re * c.re := by rw [← Int.mul_assoc, Int.mul_comm b2.re b1.re]
  have c10 : b2.re * (b1.im * c.im) = b1.im * b2.re * c.im := by rw [← Int.mul_assoc, Int.mul_comm b2.re b1.im]
  have c11 : b2.im * (b1.re * c.im) = b1.re * b2.im * c.im := by rw [← Int.mul_assoc, Int.mul_comm b2.im b1.re]
  have c12 : b2.im * (b1.im * c.re) = b1.im * b2.im * c.re := by rw [← Int.mul_assoc, Int.mul_comm b2.im b1.im]
  rw [d1, d2, d3, d4, c5, c6, c7, c8, c9, c10, c11, c12]
  omega
