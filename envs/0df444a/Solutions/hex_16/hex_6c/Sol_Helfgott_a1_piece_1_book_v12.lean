-- Prove2me | solution 1 for Helfgott.a1_piece_1_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:25:03.527346+00:00
-- url     : https://prove2.me/submissions/d619702e-ccc1-4d83-a630-b0a8155a3878

import Mathlib
import Theorems.hex_ea.hex_03.Thm_Helfgott_V12Endpoint_main_endpoint
import Theorems.hex_fc.hex_6c.Thm_Helfgott_V12Endpoint_sec_endpoint
import Theorems.hex_8d.hex_e9.Thm_Helfgott_V12Endpoint_endpoint_finish

open TernaryGoldbach.MinorArcs
open Real
set_option maxHeartbeats 4000000

theorem solution {L : ℝ} (haL : (16.4 : ℝ) ≤ L) (hLb : L ≤ 17.3) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  by_cases h0 : L ≤ 16.625
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 16.4) (sa := 4.04969) (m := 56.06265) (s := 35.91598)
        (by norm_num) haL (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 16.4) (b := 16.625) (u₁ := (2 + 0.6969)) (u₂ := (2 + 0.3621))
          (m := 56.06265) (by norm_num) haL h0
          (log_le_num 2 0.6969 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.3621 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 16.4) (b := 16.625) (u₃ := (3 + 0.5041))
          (rA := 4.19594) (rB := 5.11268) (rC := 3.94036) (rI := 3.91170)
          (rD := 5.76629) (w := 0.93248) (s := 35.91598) (by norm_num) haL h0
          (log_le_num 3 0.5041 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h1 : L ≤ 16.85
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 16.625) (sa := 4.07737) (m := 57.67234) (s := 36.12410)
        (by norm_num) (le_of_lt (lt_of_not_ge h0)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 16.625) (b := 16.85) (u₁ := (2 + 0.7120)) (u₂ := (2 + 0.3831))
          (m := 57.67234) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 2 0.7120 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.3831 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 16.625) (b := 16.85) (u₃ := (3 + 0.5175))
          (rA := 4.22267) (rB := 5.15650) (rC := 3.96881) (rI := 3.94035)
          (rD := 5.80518) (w := 0.93403) (s := 36.12410) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.5175 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h2 : L ≤ 17.075
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 16.85) (sa := 4.10487) (m := 59.28836) (s := 36.33127)
        (by norm_num) (le_of_lt (lt_of_not_ge h1)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 16.85) (b := 17.075) (u₁ := (2 + 0.7268)) (u₂ := (2 + 0.4037))
          (m := 59.28836) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 2 0.7268 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.4037 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 16.85) (b := 17.075) (u₃ := (3 + 0.5308))
          (rA := 4.24923) (rB := 5.19995) (rC := 3.99705) (rI := 3.96880)
          (rD := 5.84381) (w := 0.93556) (s := 36.33127) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 3 0.5308 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 17.075) (sa := 4.13219) (m := 60.90989) (s := 36.53753)
        (by norm_num) (le_of_lt (lt_of_not_ge h2)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 17.075) (b := 17.3) (u₁ := (2 + 0.7414)) (u₂ := (2 + 0.4238))
          (m := 60.90989) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 2 0.7414 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 2 0.4238 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 17.075) (b := 17.3) (u₃ := (3 + 0.5439))
          (rA := 4.27562) (rB := 5.24304) (rC := 4.02510) (rI := 3.99704)
          (rD := 5.88218) (w := 0.93706) (s := 36.53753) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 3 0.5439 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))

#print axioms solution
