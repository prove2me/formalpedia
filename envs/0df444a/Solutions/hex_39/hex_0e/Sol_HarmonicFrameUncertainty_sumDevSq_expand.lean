-- Prove2me | solution 1 for HarmonicFrameUncertainty.sumDevSq_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:40:25.851885+00:00
-- url     : https://prove2.me/submissions/d8179a2a-4661-446c-b8bc-840f7625e534

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (m s : Int) :
    ∀ xs : List Int,
      sumDevSq m s xs =
        m * m * sumSq xs - 2 * m * s * sumLin xs + (xs.length : Int) * (s * s)
  | [] => by simp [sumDevSq, sumSq, sumLin]
  | x :: xs => by
    have ih := solution m s xs
    simp only [sumDevSq, sumSq, sumLin, List.length_cons, ih]
    have hlen : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hlen]
    have h1 : (m * x - s) * (m * x - s) = m * m * (x * x) - 2 * m * s * x + s * s := by
      calc
        (m * x - s) * (m * x - s)
            = (m * x) * (m * x) - (m * x) * s - s * (m * x) + s * s := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        _ = m * m * (x * x) - 2 * m * s * x + s * s := by
              have a1 : (m * x) * (m * x) = m * m * (x * x) := by
                rw [Int.mul_assoc, ← Int.mul_assoc x m x, Int.mul_comm x m,
                    Int.mul_assoc m x x, ← Int.mul_assoc]
              have a2 : (m * x) * s = m * s * x := by
                rw [Int.mul_assoc, Int.mul_comm x s, ← Int.mul_assoc]
              have a3 : s * (m * x) = m * s * x := by
                rw [← Int.mul_assoc, Int.mul_comm s m]
              have a4 : 2 * m * s * x = m * s * x + m * s * x := by
                rw [Int.mul_assoc 2 m s, Int.mul_assoc 2 (m * s) x,
                    show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
              omega
    have h2 : m * m * (x * x + sumSq xs) = m * m * (x * x) + m * m * sumSq xs :=
      Int.mul_add _ _ _
    have h3 : 2 * m * s * (x + sumLin xs) = 2 * m * s * x + 2 * m * s * sumLin xs :=
      Int.mul_add _ _ _
    have h4 : ((xs.length : Int) + 1) * (s * s) = (xs.length : Int) * (s * s) + s * s := by
      rw [Int.add_mul, Int.one_mul]
    omega
