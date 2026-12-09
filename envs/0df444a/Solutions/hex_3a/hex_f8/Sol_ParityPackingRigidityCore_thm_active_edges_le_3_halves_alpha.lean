-- Prove2me | solution 1 for ParityPackingRigidityCore.thm_active_edges_le_3_halves_alpha
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:29:00.670385+00:00
-- url     : https://prove2.me/submissions/90b2420c-86cd-418e-974b-117a1f0f4dac

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore

theorem solution (t E_act q3 alpha : Nat)
    (ht : 1 ≤ t)
    (hact : t * E_act ≤ t * alpha + q3)
    (hq3 : 2 * q3 ≤ t * alpha) :
    2 * E_act ≤ 3 * alpha := by
  have h2 : t * (2 * E_act) ≤ t * (3 * alpha) := by
    have ha : t * (2 * E_act) = 2 * (t * E_act) := Nat.mul_left_comm t 2 E_act
    have hb : t * (3 * alpha) = 3 * (t * alpha) := Nat.mul_left_comm t 3 alpha
    omega
  exact Nat.le_of_mul_le_mul_left h2 (by omega : 0 < t)
