-- Prove2me | solution 1 for YMGWWPhase.bo_trace_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:49:54.732761+00:00
-- url     : https://prove2.me/submissions/d4ce3738-202a-4b74-bac8-e59394704f73

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution (L : Nat) : 2 * triSum L = L * (L + 1) := by
  induction L with
  | zero => simp [triSum]
  | succ k ih =>
    simp only [triSum]
    have h1 : 2 * (triSum k + (k + 1)) = 2 * triSum k + 2 * (k + 1) := Nat.mul_add _ _ _
    rw [h1, ih]
    have h2 : k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := (Nat.add_mul k 2 (k + 1)).symm
    rw [h2, Nat.mul_comm (k + 2) (k + 1)]
