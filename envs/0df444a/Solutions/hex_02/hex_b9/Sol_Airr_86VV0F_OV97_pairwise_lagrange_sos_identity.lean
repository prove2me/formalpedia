-- Prove2me | solution 1 for Airr_86VV0F.OV97.pairwise_lagrange_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:38:17.991938+00:00
-- url     : https://prove2.me/submissions/5b59ebbf-4285-45f2-8b4d-976be8b82519

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (M S S' T T' a b r : Int)
    (_hS : S + S' = M) (hT : T + T' = M) (ha : a + r = S * T) (hb : b + r = S' * T') :
    (M * (S' * a + S * b)) * (M * (S' * a + S * b)) - (4 * a * b) * (4 * a * b) =
      (M * (S' * a - S * b)) * (M * (S' * a - S * b)) +
      4 * a * b * (S * S' * ((T' - T) * (T' - T)) + 4 * r * (a + b + r)) := by
  have hdiff : (S' * a + S * b) * (S' * a + S * b) - (S' * a - S * b) * (S' * a - S * b) =
      4 * (S * S') * (a * b) := by
    have p1 : (S' * a + S * b) * (S' * a + S * b) =
        (S' * a) * (S' * a) + 2 * ((S' * a) * (S * b)) + (S * b) * (S * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (S * b) (S' * a)]; omega
    have p2 : (S' * a - S * b) * (S' * a - S * b) =
        (S' * a) * (S' * a) - 2 * ((S' * a) * (S * b)) + (S * b) * (S * b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (S * b) (S' * a)]; omega
    have p3 : (S' * a) * (S * b) = (S * S') * (a * b) := by ac_rfl
    have p4 : 4 * ((S * S') * (a * b)) = 4 * (S * S') * (a * b) := by ac_rfl
    rw [p1, p2, p3, ← p4]; omega
  have hM2 : M * M = (T' - T) * (T' - T) + 4 * (T * T') := by
    rw [← hT]
    have q1 : (T + T') * (T + T') = T * T + 2 * (T * T') + T' * T' := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm T' T]; omega
    have q2 : (T' - T) * (T' - T) = T' * T' - 2 * (T * T') + T * T := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm T' T]; omega
    rw [q1, q2]; omega
  have hSSTT : (S * S') * (T * T') = a * b + r * (a + b + r) := by
    have hmul : (S * S') * (T * T') = (S * T) * (S' * T') := by ac_rfl
    rw [hmul, ← ha, ← hb]
    have hexp : (a + r) * (b + r) = a * b + r * a + r * b + r * r := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm a r]; omega
    have hexp2 : r * (a + b + r) = r * a + r * b + r * r := by rw [Int.mul_add, Int.mul_add]
    rw [hexp, hexp2]; omega
  have hLHS : (M * (S' * a + S * b)) * (M * (S' * a + S * b)) -
              (M * (S' * a - S * b)) * (M * (S' * a - S * b)) =
              (M * M) * (4 * (S * S') * (a * b)) := by
    have f1 : (M * (S' * a + S * b)) * (M * (S' * a + S * b)) =
        (M * M) * ((S' * a + S * b) * (S' * a + S * b)) := by ac_rfl
    have f2 : (M * (S' * a - S * b)) * (M * (S' * a - S * b)) =
        (M * M) * ((S' * a - S * b) * (S' * a - S * b)) := by ac_rfl
    rw [f1, f2, ← Int.mul_sub, hdiff]
  have hMid : (M * M) * (4 * (S * S') * (a * b)) - (4 * a * b) * (4 * a * b) =
      4 * a * b * (S * S' * ((T' - T) * (T' - T)) + 4 * r * (a + b + r)) := by
    have g1 : (M * M) * (4 * (S * S') * (a * b)) = (4 * a * b) * ((S * S') * (M * M)) := by ac_rfl
    have g2 : (S * S') * (M * M) = S * S' * ((T' - T) * (T' - T)) + 4 * (a * b + r * (a + b + r)) := by
      rw [hM2, Int.mul_add]
      have g2a : S * S' * (4 * (T * T')) = 4 * ((S * S') * (T * T')) := by ac_rfl
      rw [g2a, hSSTT]
    have g3 : 4 * a * b * (4 * (a * b)) = (4 * a * b) * (4 * a * b) := by ac_rfl
    have g4 : 4 * a * b * (4 * (r * (a + b + r))) = 4 * a * b * (4 * r * (a + b + r)) := by ac_rfl
    rw [g1, g2, Int.mul_add 4, Int.mul_add (4 * a * b), Int.mul_add (4 * a * b), Int.mul_add (4 * a * b), g3, g4]; omega
  omega
