-- Prove2me | solution 1 for Conway99Terwilliger.solve_3a_4b
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:17:25.875463+00:00
-- url     : https://prove2.me/submissions/35fa86cd-fb62-4ad1-8456-5ad54f8b4900

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution (a b s c x y : Nat)
    (hs : a + b = s)
    (heq : 3 * a + c = 4 * b)
    (hxy : x + y = s)
    (hx : 7 * x + c = 4 * s) :
    a = x ∧ b = y := by
  have hmul : 7 * a + c = 7 * x + c := by
    calc
      7 * a + c = (4 + 3) * a + c := rfl
      _ = 4 * a + 3 * a + c := by rw [Nat.add_mul]
      _ = 4 * a + (3 * a + c) := by rw [Nat.add_assoc]
      _ = 4 * a + 4 * b := by rw [heq]
      _ = 4 * (a + b) := by rw [← Nat.mul_add]
      _ = 4 * s := by rw [hs]
      _ = 7 * x + c := hx.symm
  have ha : a = x := Nat.mul_left_cancel (by decide : 0 < 7) (Nat.add_right_cancel hmul)
  have hb_sum : x + b = x + y := by
    calc
      x + b = a + b := by rw [ha]
      _ = s := hs
      _ = x + y := hxy.symm
  exact ⟨ha, Nat.add_left_cancel hb_sum⟩
