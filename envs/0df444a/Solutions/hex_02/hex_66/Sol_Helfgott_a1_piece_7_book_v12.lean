-- Prove2me | solution 1 for Helfgott.a1_piece_7_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:25:44.040627+00:00
-- url     : https://prove2.me/submissions/eeccbe0d-746d-4951-8fe6-aa41390de0c4

import Mathlib
import Theorems.hex_ea.hex_03.Thm_Helfgott_V12Endpoint_main_endpoint
import Theorems.hex_fc.hex_6c.Thm_Helfgott_V12Endpoint_sec_endpoint
import Theorems.hex_8d.hex_e9.Thm_Helfgott_V12Endpoint_endpoint_finish

open TernaryGoldbach.MinorArcs
open Real
set_option maxHeartbeats 4000000

theorem solution {L : ℝ} (haL : (25.5 : ℝ) ≤ L) (hLb : L ≤ 29) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  by_cases h0 : L ≤ 26.375
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 25.5) (sa := 5.04975) (m := 130.87061) (s := 44.27900)
        (by norm_num) haL (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 25.5) (b := 26.375) (u₁ := (3 + 0.2021)) (u₂ := (3 + 0.0138))
          (m := 130.87061) (by norm_num) haL h0
          (log_le_num 3 0.2021 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 3 0.0138 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 25.5) (b := 26.375) (u₃ := (3 + 0.9657))
          (rA := 5.23029) (rB := 6.75570) (rC := 5.02757) (rI := 4.93977)
          (rD := 7.26292) (w := 0.98433) (s := 44.27900) (by norm_num) haL h0
          (log_le_num 3 0.9657 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h1 : L ≤ 27.25
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 26.375) (sa := 5.13565) (m := 138.00747) (s := 44.97722)
        (by norm_num) (le_of_lt (lt_of_not_ge h0)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 26.375) (b := 27.25) (u₁ := (3 + 0.2371)) (u₂ := (3 + 0.0558))
          (m := 138.00747) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.2371 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 3 0.0558 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 26.375) (b := 27.25) (u₃ := (3 + 0.9983))
          (rA := 5.31328) (rB := 6.88400) (rC := 5.11385) (rI := 5.02756)
          (rD := 7.38242) (w := 0.98789) (s := 44.97722) (by norm_num) (le_of_lt (lt_of_not_ge h0)) h1
          (log_le_num 3 0.9983 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  by_cases h2 : L ≤ 28.125
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 27.25) (sa := 5.22015) (m := 145.20441) (s := 45.66916)
        (by norm_num) (le_of_lt (lt_of_not_ge h1)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 27.25) (b := 28.125) (u₁ := (3 + 0.2709)) (u₂ := (3 + 0.0962))
          (m := 145.20441) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 3 0.2709 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 3 0.0962 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 27.25) (b := 28.125) (u₃ := (4 + 0.0299))
          (rA := 5.39499) (rB := 7.00996) (rC := 5.19870) (rI := 5.11384)
          (rD := 7.50000) (w := 0.99133) (s := 45.66916) (by norm_num) (le_of_lt (lt_of_not_ge h1)) h2
          (log_le_num 4 0.0299 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))
  · exact Helfgott.V12Endpoint.endpoint_finish (a := 28.125) (sa := 5.30330) (m := 152.45688) (s := 46.35513)
        (by norm_num) (le_of_lt (lt_of_not_ge h2)) (by norm_num) (by norm_num) (by norm_num)
        (Helfgott.V12Endpoint.main_endpoint (a := 28.125) (b := 29) (u₁ := (3 + 0.3036)) (u₂ := (3 + 0.1350))
          (m := 152.45688) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 3 0.3036 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (log_le_num 3 0.1350 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by norm_num) (by norm_num))
        (Helfgott.V12Endpoint.sec_endpoint (a := 28.125) (b := 29) (u₃ := (4 + 0.0605))
          (rA := 5.47549) (rB := 7.13369) (rC := 5.28218) (rI := 5.19869)
          (rD := 7.61578) (w := 0.99465) (s := 46.35513) (by norm_num) (le_of_lt (lt_of_not_ge h2)) hLb
          (log_le_num 4 0.0605 (by norm_num) (by norm_num) (by norm_num [taylor6]))
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num)
          (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          (by norm_num) (by norm_num) (by norm_num))

#print axioms solution
