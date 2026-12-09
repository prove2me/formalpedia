-- Prove2me | solution 1 for Projective2DesignKyFan.universal_constant_reduction_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:30:02.367463+00:00
-- url     : https://prove2.me/submissions/b3255238-2e3e-4afd-aa01-c863339f9983

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem solution (beta k u0 : Int)
    (hu0 : (beta * k + 2) * (u0 * u0) = beta) :
    (beta * k - beta + 2)
      * ((beta * k + 2) * (k * (u0 * u0 * (1 + 2 * u0)) + (1 + 2 * u0 + 3 * (u0 * u0)))
         - (beta + 2))
    = 2 * u0 * (1 + u0) * (1 + u0) * (beta * k + 2) * (2 + (k - 1) * (beta * k + 2) * u0) := by
  let M := beta * k + 2
  have hM : M * (u0 * u0) = beta := hu0
  have lhs_inner :
      M * (k * (u0 * u0 * (1 + 2 * u0)) + (1 + 2 * u0 + 3 * (u0 * u0))) - (beta + 2)
      = (2 * beta * k + 2 * beta) + (4 * beta * k + 4) * u0 := by
    have e1 : M * (k * (u0 * u0 * (1 + 2 * u0))) = k * beta * (1 + 2 * u0) := by
      calc M * (k * (u0 * u0 * (1 + 2 * u0)))
          = k * ((M * (u0 * u0)) * (1 + 2 * u0)) := by
              rw [Int.mul_left_comm M k, ← Int.mul_assoc M (u0 * u0) (1 + 2 * u0)]
        _ = k * (beta * (1 + 2 * u0)) := by rw [hM]
        _ = k * beta * (1 + 2 * u0) := by rw [← Int.mul_assoc]
    have e2 : M * (3 * (u0 * u0)) = 3 * beta := by
      rw [Int.mul_left_comm M 3 (u0 * u0), hM]
    have e3 : M * (1 + 2 * u0 + 3 * (u0 * u0)) = M + 2 * (M * u0) + 3 * beta := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one, e2, Int.mul_left_comm M 2 u0]
    have e4 : M * (k * (u0 * u0 * (1 + 2 * u0)) + (1 + 2 * u0 + 3 * (u0 * u0)))
        = k * beta * (1 + 2 * u0) + (M + 2 * (M * u0) + 3 * beta) := by
      rw [Int.mul_add, e1, e3]
    have e5 : k * beta * (1 + 2 * u0) = beta * k + 2 * (beta * k * u0) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_comm k beta, Int.mul_left_comm (beta * k) 2 u0]
    have e6 : M * u0 = beta * k * u0 + 2 * u0 := by
      dsimp [M]; rw [Int.add_mul]
    have e7 : (4 * beta * k + 4) * u0 = 4 * (beta * k * u0) + 4 * u0 := by
      rw [Int.add_mul, Int.mul_assoc 4 beta k, Int.mul_assoc 4 (beta * k) u0]
    have e8 : 2 * beta * k = 2 * (beta * k) := Int.mul_assoc 2 beta k
    rw [e4, e5, e6, e7]
    dsimp [M] at *
    omega
  rw [lhs_inner]
  -- Now simplify RHS using M * u0^2 = beta!
  have rhs_factor1 : 2 * u0 * (1 + u0) * (1 + u0) * M
      = 2 * (M * u0) + 4 * beta + 2 * (beta * u0) := by
    have p1 : (1 + u0) * (1 + u0) = 1 + 2 * u0 + u0 * u0 := by
      have a := Int.add_mul 1 u0 (1 + u0)
      have b := Int.mul_add u0 1 u0
      omega
    have p2 : 2 * u0 * (1 + u0) * (1 + u0) = 2 * u0 + 4 * (u0 * u0) + 2 * (u0 * (u0 * u0)) := by
      rw [Int.mul_assoc (2 * u0) (1 + u0) (1 + u0), p1, Int.mul_add, Int.mul_add, Int.mul_one]
      have q1 : 2 * u0 * (2 * u0) = 4 * (u0 * u0) := by
        rw [Int.mul_assoc 2 u0 (2 * u0), Int.mul_left_comm u0 2 u0, ← Int.mul_assoc 2 2 (u0 * u0)]
        omega
      have q2 : 2 * u0 * (u0 * u0) = 2 * (u0 * (u0 * u0)) := Int.mul_assoc 2 u0 (u0 * u0)
      rw [q1, q2]
    rw [p2, Int.add_mul, Int.add_mul]
    have r1 : 2 * u0 * M = 2 * (M * u0) := by
      rw [Int.mul_assoc 2 u0 M, Int.mul_comm u0 M]
    have r2 : 4 * (u0 * u0) * M = 4 * beta := by
      rw [Int.mul_assoc 4 (u0 * u0) M, Int.mul_comm (u0 * u0) M, hM]
    have r3 : 2 * (u0 * (u0 * u0)) * M = 2 * (beta * u0) := by
      rw [Int.mul_assoc 2 (u0 * (u0 * u0)) M, Int.mul_assoc u0 (u0 * u0) M,
          Int.mul_comm (u0 * u0) M, hM, Int.mul_comm u0 beta]
    rw [r1, r2, r3]
  rw [rhs_factor1]
  -- Expand both sides completely in terms of M*u0, beta, k, u0 using M*u0^2 = beta
  let B := 2 * (M * u0) + 4 * beta + 2 * (beta * u0)
  have rhs_exp : B * (2 + (k - 1) * M * u0) = B * 2 + B * ((k - 1) * M * u0) := Int.mul_add B 2 _
  rw [rhs_exp]
  have eB2 : B * ((k - 1) * M * u0)
      = 2 * ((k - 1) * M * beta) + 4 * ((k - 1) * beta * (M * u0)) + 2 * ((k - 1) * beta * beta) := by
    dsimp [B]
    rw [Int.add_mul, Int.add_mul]
    have t1 : 2 * (M * u0) * ((k - 1) * M * u0) = 2 * ((k - 1) * M * beta) := by
      calc 2 * (M * u0) * ((k - 1) * M * u0)
          = 2 * ((k - 1) * M * (M * (u0 * u0))) := by
              rw [Int.mul_assoc 2 (M * u0) ((k - 1) * M * u0)]
              apply congrArg (2 * ·)
              calc (M * u0) * ((k - 1) * M * u0)
                  = ((k - 1) * M) * ((M * u0) * u0) := by
                      rw [← Int.mul_assoc (M * u0) ((k - 1) * M) u0,
                          Int.mul_comm (M * u0) ((k - 1) * M),
                          Int.mul_assoc ((k - 1) * M) (M * u0) u0]
                _ = ((k - 1) * M) * (M * (u0 * u0)) := by rw [Int.mul_assoc M u0 u0]
        _ = 2 * ((k - 1) * M * beta) := by rw [hM]
    have t2 : 4 * beta * ((k - 1) * M * u0) = 4 * ((k - 1) * beta * (M * u0)) := by
      rw [Int.mul_assoc 4 beta ((k - 1) * M * u0)]
      apply congrArg (4 * ·)
      rw [Int.mul_assoc (k - 1) M u0, Int.mul_left_comm beta (k - 1) (M * u0),
          ← Int.mul_assoc (k - 1) beta (M * u0)]
    have t3 : 2 * (beta * u0) * ((k - 1) * M * u0) = 2 * ((k - 1) * beta * beta) := by
      calc 2 * (beta * u0) * ((k - 1) * M * u0)
          = 2 * ((k - 1) * beta * (M * (u0 * u0))) := by
              rw [Int.mul_assoc 2 (beta * u0) ((k - 1) * M * u0)]
              apply congrArg (2 * ·)
              calc (beta * u0) * ((k - 1) * M * u0)
                  = (k - 1) * beta * (u0 * (M * u0)) := by
                      rw [Int.mul_assoc (k - 1) M u0, Int.mul_left_comm (beta * u0) (k - 1) (M * u0),
                          Int.mul_assoc beta u0 (M * u0), ← Int.mul_assoc (k - 1) beta (u0 * (M * u0))]
                _ = (k - 1) * beta * (M * (u0 * u0)) := by
                      rw [Int.mul_left_comm u0 M u0]
        _ = 2 * ((k - 1) * beta * beta) := by rw [hM]
    rw [t1, t2, t3]
  rw [eB2]
  -- Now compare constant part and u0-coefficient part (both are pure polynomial identities in beta, k, u0)!
  have k1_M : (k - 1) * M = beta * (k * k) - beta * k + 2 * k - 2 := by
    dsimp [M]
    have a := Int.sub_mul k 1 (beta * k + 2)
    have b := Int.mul_add k (beta * k) 2
    have c : k * (beta * k) = beta * (k * k) := by rw [Int.mul_left_comm]
    omega
  have k1_M_b : (k - 1) * M * beta = beta * beta * (k * k) - beta * beta * k + 2 * (beta * k) - 2 * beta := by
    rw [k1_M]
    have a := Int.sub_mul (beta * (k * k) - beta * k + 2 * k) 2 beta
    have b := Int.add_mul (beta * (k * k) - beta * k) (2 * k) beta
    have c := Int.sub_mul (beta * (k * k)) (beta * k) beta
    have d1 : beta * (k * k) * beta = beta * beta * (k * k) := by rw [Int.mul_right_comm]
    have d2 : beta * k * beta = beta * beta * k := by rw [Int.mul_right_comm]
    have d3 : 2 * k * beta = 2 * (beta * k) := by rw [Int.mul_assoc 2 k beta, Int.mul_comm k beta]
    omega
  have k1_bb : (k - 1) * beta * beta = beta * beta * k - beta * beta := by
    have a := Int.sub_mul k 1 beta
    rw [a, Int.one_mul, Int.sub_mul]
    have c : k * beta * beta = beta * beta * k := by
      rw [Int.mul_comm k beta, Int.mul_right_comm]
    rw [c]
  have lhs_const : (beta * k - beta + 2) * (2 * beta * k + 2 * beta)
      = 2 * (beta * beta * (k * k)) - 2 * (beta * beta) + 4 * (beta * k) + 4 * beta := by
    have a := Int.mul_add (beta * k - beta + 2) (2 * beta * k) (2 * beta)
    have b1 := Int.add_mul (beta * k - beta) 2 (2 * beta * k)
    have b2 := Int.sub_mul (beta * k) beta (2 * beta * k)
    have c1 := Int.add_mul (beta * k - beta) 2 (2 * beta)
    have c2 := Int.sub_mul (beta * k) beta (2 * beta)
    have t1 : beta * k * (2 * beta * k) = 2 * (beta * beta * (k * k)) := by
      rw [Int.mul_assoc 2 beta k, Int.mul_left_comm (beta * k) 2 (beta * k)]
      apply congrArg (2 * ·)
      rw [Int.mul_assoc beta k (beta * k), Int.mul_left_comm k beta k, ← Int.mul_assoc beta beta (k * k)]
    have t2 : beta * (2 * beta * k) = 2 * (beta * beta * k) := by
      rw [Int.mul_assoc 2 beta k, Int.mul_left_comm beta 2 (beta * k), ← Int.mul_assoc beta beta k]
    have t3 : 2 * (2 * beta * k) = 4 * (beta * k) := by
      rw [Int.mul_assoc 2 beta k, ← Int.mul_assoc 2 2 (beta * k)]; omega
    have t4 : beta * k * (2 * beta) = 2 * (beta * beta * k) := by
      rw [Int.mul_left_comm (beta * k) 2 beta, Int.mul_right_comm beta k beta]
    have t5 : beta * (2 * beta) = 2 * (beta * beta) := by
      rw [Int.mul_left_comm beta 2 beta]
    omega
  have lhs_u0 : (beta * k - beta + 2) * ((4 * beta * k + 4) * u0)
      = 4 * (beta * beta * k * (k * u0)) - 4 * (beta * beta * (k * u0))
        + 12 * (beta * k * u0) - 4 * (beta * u0) + 8 * u0 := by
    rw [← Int.mul_assoc]
    have p1 : (beta * k - beta + 2) * (4 * beta * k + 4)
        = 4 * (beta * beta * (k * k)) - 4 * (beta * beta * k) + 12 * (beta * k) - 4 * beta + 8 := by
      have a := Int.mul_add (beta * k - beta + 2) (4 * beta * k) 4
      have b1 := Int.add_mul (beta * k - beta) 2 (4 * beta * k)
      have b2 := Int.sub_mul (beta * k) beta (4 * beta * k)
      have t1 : beta * k * (4 * beta * k) = 4 * (beta * beta * (k * k)) := by
        rw [Int.mul_assoc 4 beta k, Int.mul_left_comm (beta * k) 4 (beta * k)]
        apply congrArg (4 * ·)
        rw [Int.mul_assoc beta k (beta * k), Int.mul_left_comm k beta k, ← Int.mul_assoc beta beta (k * k)]
      have t2 : beta * (4 * beta * k) = 4 * (beta * beta * k) := by
        rw [Int.mul_assoc 4 beta k, Int.mul_left_comm beta 4 (beta * k), ← Int.mul_assoc beta beta k]
      have t3 : 2 * (4 * beta * k) = 8 * (beta * k) := by
        rw [Int.mul_assoc 4 beta k, ← Int.mul_assoc 2 4 (beta * k)]; omega
      omega
    rw [p1]
    have s1 := Int.add_mul (4 * (beta * beta * (k * k)) - 4 * (beta * beta * k) + 12 * (beta * k) - 4 * beta) 8 u0
    have s2 := Int.sub_mul (4 * (beta * beta * (k * k)) - 4 * (beta * beta * k) + 12 * (beta * k)) (4 * beta) u0
    have s3 := Int.add_mul (4 * (beta * beta * (k * k)) - 4 * (beta * beta * k)) (12 * (beta * k)) u0
    have s4 := Int.sub_mul (4 * (beta * beta * (k * k))) (4 * (beta * beta * k)) u0
    have r1 : 4 * (beta * beta * (k * k)) * u0 = 4 * (beta * beta * k * (k * u0)) := by
      rw [Int.mul_assoc 4 _ u0, Int.mul_assoc (beta * beta) (k * k) u0,
          Int.mul_assoc k k u0, ← Int.mul_assoc (beta * beta) k (k * u0)]
    have r2 : 4 * (beta * beta * k) * u0 = 4 * (beta * beta * (k * u0)) := by
      rw [Int.mul_assoc 4 _ u0, Int.mul_assoc (beta * beta) k u0]
    have r3 : 12 * (beta * k) * u0 = 12 * (beta * k * u0) := Int.mul_assoc 12 (beta * k) u0
    have r4 : 4 * beta * u0 = 4 * (beta * u0) := Int.mul_assoc 4 beta u0
    omega
  have rhs_u0_term : (k - 1) * beta * (M * u0)
      = beta * beta * k * (k * u0) - beta * beta * (k * u0) + 2 * (beta * k * u0) - 2 * (beta * u0) := by
    have m1 : M * u0 = beta * k * u0 + 2 * u0 := by dsimp [M]; rw [Int.add_mul]
    rw [m1, Int.mul_add]
    have a1 := Int.sub_mul k 1 beta
    have a2 : (k - 1) * beta = beta * k - beta := by rw [Int.mul_comm k beta] at a1; omega
    rw [a2]
    have b1 := Int.sub_mul (beta * k) beta (beta * k * u0)
    have b2 := Int.sub_mul (beta * k) beta (2 * u0)
    have c1 : beta * k * (beta * k * u0) = beta * beta * k * (k * u0) := by
      rw [Int.mul_assoc beta k (beta * k * u0), Int.mul_assoc beta k u0,
          Int.mul_left_comm k beta (k * u0), ← Int.mul_assoc beta beta (k * (k * u0)),
          ← Int.mul_assoc (beta * beta) k (k * u0)]
    have c2 : beta * (beta * k * u0) = beta * beta * (k * u0) := by
      rw [Int.mul_assoc beta k u0, ← Int.mul_assoc beta beta (k * u0)]
    have c3 : beta * k * (2 * u0) = 2 * (beta * k * u0) := by
      rw [Int.mul_left_comm (beta * k) 2 u0]
    have c4 : beta * (2 * u0) = 2 * (beta * u0) := by
      rw [Int.mul_left_comm beta 2 u0]
    omega
  have m1 : M * u0 = beta * k * u0 + 2 * u0 := by dsimp [M]; rw [Int.add_mul]
  have eB_2 : B * 2 = 4 * (beta * k * u0) + 8 * u0 + 8 * beta + 4 * (beta * u0) := by
    dsimp [B]; rw [m1]; omega
  rw [Int.mul_add (beta * k - beta + 2), lhs_const, lhs_u0, eB_2, k1_M_b, k1_bb, rhs_u0_term]
  omega
