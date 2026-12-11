-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.f4_theta_biunimodular_all_theta
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:15:40.353416+00:00
-- url     : https://prove2.me/submissions/f5f89e37-b058-4be3-a4cf-89ceeca644ab

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (ct st R : Int) (h : ct * ct + st * st = R * R) :
    -- Row 1: (v1+v2+v3+v4)^2 = 4 for all 4 vectors
    ((1 + 1 + 1 + (-1))^2 = 4 ∧ (1 + (-1) + 1 + 1)^2 = 4 ∧
     (1 + 1 + (-1) + 1)^2 = 4 ∧ (1 + (-1) + (-1) + (-1))^2 = 4) ∧
    -- Row 3: (v1-v2+v3-v4)^2 = 4 for all 4 vectors
    ((1 - 1 + 1 - (-1))^2 = 4 ∧ (1 - (-1) + 1 - 1)^2 = 4 ∧
     (1 - 1 + (-1) - 1)^2 = 4 ∧ (1 - (-1) + (-1) - (-1))^2 = 4) ∧
    -- Rows 2 & 4: |2*e^{i*theta}|^2 = 4*R^2 and |2|^2 = 4
    ((2 * ct) * (2 * ct) + (2 * st) * (2 * st) = 4 * (R * R) ∧
     ((-2) * ct) * ((-2) * ct) + ((-2) * st) * ((-2) * st) = 4 * (R * R)) := by
  refine ⟨by decide, by decide, ?_⟩
  have ha : (2 * ct) * (2 * ct) = 4 * (ct * ct) := by
    rw [Int.mul_assoc, ← Int.mul_assoc ct 2 ct, Int.mul_comm ct 2, Int.mul_assoc, ← Int.mul_assoc]
    rfl
  have hb : (2 * st) * (2 * st) = 4 * (st * st) := by
    rw [Int.mul_assoc, ← Int.mul_assoc st 2 st, Int.mul_comm st 2, Int.mul_assoc, ← Int.mul_assoc]
    rfl
  have hc : ((-2) * ct) * ((-2) * ct) = 4 * (ct * ct) := by
    rw [Int.mul_assoc, ← Int.mul_assoc ct (-2) ct, Int.mul_comm ct (-2), Int.mul_assoc, ← Int.mul_assoc]
    rfl
  have hd : ((-2) * st) * ((-2) * st) = 4 * (st * st) := by
    rw [Int.mul_assoc, ← Int.mul_assoc st (-2) st, Int.mul_comm st (-2), Int.mul_assoc, ← Int.mul_assoc]
    rfl
  omega
