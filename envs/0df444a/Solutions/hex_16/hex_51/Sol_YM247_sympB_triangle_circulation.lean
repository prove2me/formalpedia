-- Prove2me | solution 1 for YM247.sympB_triangle_circulation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:20:53.042919+00:00
-- url     : https://prove2.me/submissions/49e54dd4-a316-4e69-9c56-465d71d390f6

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (x r1 r2 : Vec4) :
    let add4 (a b : Vec4) : Vec4 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
    let sub4 (a b : Vec4) : Vec4 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)
    let neg4 (a : Vec4) : Vec4 := (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)
    sympB x r1 + sympB (add4 x r1) (sub4 r2 r1) + sympB (add4 x r2) (neg4 r2) = sympB r1 r2 := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases r1 with ⟨a0, a1, a2, a3⟩
  rcases r2 with ⟨b0, b1, b2, b3⟩
  dsimp [sympB]
  have h1 : (x0 * a1 - x1 * a0) + ((x0 + a0) * (b1 - a1) - (x1 + a1) * (b0 - a0))
            + ((x0 + b0) * (-b1) - (x1 + b1) * (-b0)) = a0 * b1 - a1 * b0 := by
    have p1 : (x0 + a0) * (b1 - a1) = x0 * b1 - x0 * a1 + a0 * b1 - a0 * a1 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    have p2 : (x1 + a1) * (b0 - a0) = x1 * b0 - x1 * a0 + a1 * b0 - a1 * a0 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    have p3 : (x0 + b0) * (-b1) = -(x0 * b1) - b0 * b1 := by
      rw [Int.add_mul, Int.mul_neg, Int.mul_neg]; omega
    have p4 : (x1 + b1) * (-b0) = -(x1 * b0) - b1 * b0 := by
      rw [Int.add_mul, Int.mul_neg, Int.mul_neg]; omega
    have c1 : a0 * a1 = a1 * a0 := Int.mul_comm a0 a1
    have c2 : b0 * b1 = b1 * b0 := Int.mul_comm b0 b1
    omega
  have h2 : (x2 * a3 - x3 * a2) + ((x2 + a2) * (b3 - a3) - (x3 + a3) * (b2 - a2))
            + ((x2 + b2) * (-b3) - (x3 + b3) * (-b2)) = a2 * b3 - a3 * b2 := by
    have p1 : (x2 + a2) * (b3 - a3) = x2 * b3 - x2 * a3 + a2 * b3 - a2 * a3 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    have p2 : (x3 + a3) * (b2 - a2) = x3 * b2 - x3 * a2 + a3 * b2 - a3 * a2 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    have p3 : (x2 + b2) * (-b3) = -(x2 * b3) - b2 * b3 := by
      rw [Int.add_mul, Int.mul_neg, Int.mul_neg]; omega
    have p4 : (x3 + b3) * (-b2) = -(x3 * b2) - b3 * b2 := by
      rw [Int.add_mul, Int.mul_neg, Int.mul_neg]; omega
    have c1 : a2 * a3 = a3 * a2 := Int.mul_comm a2 a3
    have c2 : b2 * b3 = b3 * b2 := Int.mul_comm b2 b3
    omega
  omega
