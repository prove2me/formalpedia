-- Prove2me | solution 1 for SignedHermitianBN.double_neg_root_quintic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:34:32.967057+00:00
-- url     : https://prove2.me/submissions/9a34a849-594a-4cb0-aff6-579c87bec331

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution (x y : Int) :
    (x + y) * (x + y) * (x * x * x - 2 * y * (x * x) + (3 * (y * y) - 5) * x + (10 * y - 4 * (y * y * y))) =
      x * x * x * x * x - 5 * (x * x * x) + (15 * (y * y) - 5 * (y * y * y * y)) * x +
        (10 * (y * y * y) - 4 * (y * y * y * y * y)) := by
  have hxy : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
    have h2 : 2 * (x * y) = x * y + x * y := by
      have d2 : (2 : Int) = 1 + 1 := rfl
      rw [d2, Int.add_mul, Int.one_mul]
    omega
  rw [hxy]
  -- Expand each of the 3 terms of (x^2 + 2xy + y^2) against the cubic
  let Q := x * x * x - 2 * y * (x * x) + (3 * (y * y) - 5) * x + (10 * y - 4 * (y * y * y))
  change (x * x + 2 * (x * y) + y * y) * Q = _
  rw [Int.add_mul, Int.add_mul]
  have t1 : (x * x) * Q =
      x * x * x * x * x - 2 * (x * x * x * x * y) + 3 * (x * x * x * y * y) - 5 * (x * x * x) +
        10 * (x * x * y) - 4 * (x * x * y * y * y) := by
    dsimp [Q]
    rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]
    have a1 : x * x * (x * x * x) = x * x * x * x * x := by
      rw [← Int.mul_assoc (x * x) (x * x) x, ← Int.mul_assoc (x * x) x x]
    have a2 : x * x * (2 * y * (x * x)) = 2 * (x * x * x * x * y) := by
      rw [Int.mul_comm (2 * y) (x * x), ← Int.mul_assoc (x * x) (x * x) (2 * y),
          ← Int.mul_assoc (x * x * (x * x)) 2 y, Int.mul_comm (x * x * (x * x)) 2,
          Int.mul_assoc 2 (x * x * (x * x)) y, ← Int.mul_assoc (x * x) x x]
    have a3 : x * x * ((3 * (y * y) - 5) * x) = 3 * (x * x * x * y * y) - 5 * (x * x * x) := by
      rw [Int.sub_mul, Int.mul_sub]
      have b1 : x * x * (3 * (y * y) * x) = 3 * (x * x * x * y * y) := by
        rw [Int.mul_comm (3 * (y * y)) x, ← Int.mul_assoc (x * x) x (3 * (y * y)),
            Int.mul_left_comm (x * x * x) 3 (y * y), Int.mul_assoc (x * x * x) y y]
      have b2 : x * x * (5 * x) = 5 * (x * x * x) := by
        rw [Int.mul_left_comm (x * x) 5 x]
      rw [b1, b2]
    have a4 : x * x * (10 * y) = 10 * (x * x * y) := by
      rw [Int.mul_left_comm (x * x) 10 y]
    have a5 : x * x * (4 * (y * y * y)) = 4 * (x * x * y * y * y) := by
      rw [Int.mul_left_comm (x * x) 4 (y * y * y), ← Int.mul_assoc (x * x) (y * y) y, ← Int.mul_assoc (x * x) y y]
    rw [a1, a2, a3, a4, a5]; omega
  have t2 : (2 * (x * y)) * Q =
      2 * (x * x * x * x * y) - 4 * (x * x * x * y * y) + 6 * (x * x * y * y * y) - 10 * (x * x * y) +
        20 * (x * y * y) - 8 * (x * y * y * y * y) := by
    dsimp [Q]
    rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]
    have a1 : 2 * (x * y) * (x * x * x) = 2 * (x * x * x * x * y) := by
      rw [Int.mul_assoc 2 (x * y) (x * x * x)]
      congr 1
      rw [Int.mul_comm (x * y) (x * x * x), ← Int.mul_assoc (x * x * x) x y]
    have a2 : 2 * (x * y) * (2 * y * (x * x)) = 4 * (x * x * x * y * y) := by
      have c1 : 2 * (x * y) * (2 * y * (x * x)) = (2 * 2) * ((x * x * x) * (y * y)) := by
        rw [Int.mul_assoc 2 y (x * x), Int.mul_assoc 2 (x * y) (2 * (y * (x * x))),
            Int.mul_left_comm (x * y) 2 (y * (x * x)), ← Int.mul_assoc 2 2 _]
        congr 1
        rw [Int.mul_comm y (x * x), ← Int.mul_assoc (x * y) (x * x) y,
            Int.mul_right_comm x y (x * x),
            Int.mul_assoc (x * (x * x)) y y, ← Int.mul_assoc x x x]
      rw [c1, ← Int.mul_assoc (x * x * x) y y]; rfl
    have a3 : 2 * (x * y) * ((3 * (y * y) - 5) * x) = 6 * (x * x * y * y * y) - 10 * (x * x * y) := by
      rw [Int.sub_mul, Int.mul_sub]
      have b1 : 2 * (x * y) * (3 * (y * y) * x) = 6 * (x * x * y * y * y) := by
        have c1 : 2 * (x * y) * (3 * (y * y) * x) = (2 * 3) * (x * x * y * y * y) := by
          rw [Int.mul_assoc 2 (x * y) (3 * (y * y) * x), Int.mul_assoc 3 (y * y) x,
              Int.mul_left_comm (x * y) 3 ((y * y) * x), ← Int.mul_assoc 2 3 _]
          congr 1
          rw [Int.mul_comm (y * y) x, ← Int.mul_assoc (x * y) x (y * y),
              Int.mul_right_comm x y x, Int.mul_assoc (x * x) y (y * y),
              ← Int.mul_assoc (x * x) y (y * y), ← Int.mul_assoc (x * x * y) y y]
        rw [c1]; rfl
      have b2 : 2 * (x * y) * (5 * x) = 10 * (x * x * y) := by
        have c2 : 2 * (x * y) * (5 * x) = (2 * 5) * (x * x * y) := by
          rw [Int.mul_assoc 2 (x * y) (5 * x), Int.mul_left_comm (x * y) 5 x, ← Int.mul_assoc 2 5 _]
          congr 1
          rw [Int.mul_right_comm x y x]
        rw [c2]; rfl
      rw [b1, b2]
    have a4 : 2 * (x * y) * (10 * y) = 20 * (x * y * y) := by
      have c4 : 2 * (x * y) * (10 * y) = (2 * 10) * (x * y * y) := by
        rw [Int.mul_assoc 2 (x * y) (10 * y), Int.mul_left_comm (x * y) 10 y, ← Int.mul_assoc 2 10 _]
      rw [c4]; rfl
    have a5 : 2 * (x * y) * (4 * (y * y * y)) = 8 * (x * y * y * y * y) := by
      have c5 : 2 * (x * y) * (4 * (y * y * y)) = (2 * 4) * (x * y * y * y * y) := by
        rw [Int.mul_assoc 2 (x * y) (4 * (y * y * y)), Int.mul_left_comm (x * y) 4 (y * y * y), ← Int.mul_assoc 2 4 _]
        congr 1
        rw [← Int.mul_assoc (x * y) (y * y) y, ← Int.mul_assoc (x * y) y y]
      rw [c5]; rfl
    rw [a1, a2, a3, a4, a5]; omega
  have t3 : (y * y) * Q =
      x * x * x * y * y - 2 * (x * x * y * y * y) + 3 * (x * y * y * y * y) - 5 * (x * y * y) +
        10 * (y * y * y) - 4 * (y * y * y * y * y) := by
    dsimp [Q]
    rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub]
    have a1 : y * y * (x * x * x) = x * x * x * y * y := by
      rw [Int.mul_comm (y * y) (x * x * x), ← Int.mul_assoc (x * x * x) y y]
    have a2 : y * y * (2 * y * (x * x)) = 2 * (x * x * y * y * y) := by
      rw [Int.mul_assoc 2 y (x * x), Int.mul_left_comm (y * y) 2 (y * (x * x))]
      congr 1
      rw [Int.mul_comm y (x * x), Int.mul_left_comm (y * y) (x * x) y, ← Int.mul_assoc (x * x) (y * y) y, ← Int.mul_assoc (x * x) y y]
    have a3 : y * y * ((3 * (y * y) - 5) * x) = 3 * (x * y * y * y * y) - 5 * (x * y * y) := by
      rw [Int.sub_mul, Int.mul_sub]
      have b1 : y * y * (3 * (y * y) * x) = 3 * (x * y * y * y * y) := by
        rw [Int.mul_comm (3 * (y * y)) x, Int.mul_left_comm (y * y) x (3 * (y * y)),
            Int.mul_left_comm (y * y) 3 (y * y), Int.mul_left_comm x 3 (y * y * (y * y)),
            ← Int.mul_assoc (y * y) y y, ← Int.mul_assoc x (y * y * y) y,
            ← Int.mul_assoc x (y * y) y, ← Int.mul_assoc x y y]
      have b2 : y * y * (5 * x) = 5 * (x * y * y) := by
        rw [Int.mul_left_comm (y * y) 5 x, Int.mul_comm (y * y) x, ← Int.mul_assoc x y y]
      rw [b1, b2]
    have a4 : y * y * (10 * y) = 10 * (y * y * y) := by
      rw [Int.mul_left_comm (y * y) 10 y]
    have a5 : y * y * (4 * (y * y * y)) = 4 * (y * y * y * y * y) := by
      rw [Int.mul_left_comm (y * y) 4 (y * y * y), ← Int.mul_assoc (y * y) (y * y) y, ← Int.mul_assoc (y * y) y y]
    rw [a1, a2, a3, a4, a5]; omega
  have hrhs : (15 * (y * y) - 5 * (y * y * y * y)) * x = 15 * (x * y * y) - 5 * (x * y * y * y * y) := by
    rw [Int.sub_mul]
    have b1 : 15 * (y * y) * x = 15 * (x * y * y) := by
      rw [Int.mul_assoc 15 (y * y) x, Int.mul_comm (y * y) x, ← Int.mul_assoc x y y]
    have b2 : 5 * (y * y * y * y) * x = 5 * (x * y * y * y * y) := by
      rw [Int.mul_assoc 5 (y * y * y * y) x, Int.mul_comm (y * y * y * y) x,
          ← Int.mul_assoc x (y * y * y) y, ← Int.mul_assoc x (y * y) y, ← Int.mul_assoc x y y]
    rw [b1, b2]
  rw [t1, t2, t3, hrhs]
  omega
