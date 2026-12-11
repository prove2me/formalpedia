-- Prove2me | solution 1 for RechtReSharp.exact_S2_lower_bound_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:43:30.996151+00:00
-- url     : https://prove2.me/submissions/24e1b351-abad-4e27-b7ed-861f930dd117

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Theorems.hex_b2.hex_77.Thm_RechtReSharp_sum_j2_closed
import Theorems.hex_d5.hex_9e.Thm_RechtReSharp_sum_j3_closed
import Theorems.hex_f4.hex_98.Thm_RechtReSharp_sum_j4_closed
import Theorems.hex_ad.hex_04.Thm_RechtReSharp_sum_j_closed

open RechtReSharp

theorem solution (k : Nat) (n : Int) :
    1080 * (B1 k n * B1 k n * powSum 2 k - B2 k n * powSum 1 k * powSum 1 k) =
      (k : Int) * (k : Int) * (k : Int) *
      ((k : Int) - 1) * ((k : Int) - 1) * ((k : Int) - 1) *
      ((k : Int) - 2) * ((k : Int) + 1) * (15 * n - 14 * (k : Int) + 7) := by
  unfold B1 B2
  have h1 := sum_j_closed k
  have h2 := sum_j2_closed k
  have h3 := sum_j3_closed k
  have h4 := sum_j4_closed k
  have h8 : 8 * (1080 * ((n * powSum 1 k - powSum 2 k) * (n * powSum 1 k - powSum 2 k) * powSum 2 k
      - (n * n * powSum 2 k - 2 * n * powSum 3 k + powSum 4 k) * powSum 1 k * powSum 1 k)) =
    8 * ((k : Int) * (k : Int) * (k : Int) *
      ((k : Int) - 1) * ((k : Int) - 1) * ((k : Int) - 1) *
      ((k : Int) - 2) * ((k : Int) + 1) * (15 * n - 14 * (k : Int) + 7)) := by
    grind
  omega
