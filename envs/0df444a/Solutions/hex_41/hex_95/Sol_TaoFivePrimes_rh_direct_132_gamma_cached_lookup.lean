-- Prove2me | solution 1 for TaoFivePrimes.rh_direct_132_gamma_cached_lookup
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:38:37.380247+00:00
-- url     : https://prove2.me/submissions/a4a290c7-032a-418e-aba0-f92afdebfa6e

import Definitions.hex_41.hex_63.Def_TaoFivePrimes_RHDirect132CachedRule
import Definitions.hex_26.hex_05.Def_TaoFivePrimes_RHDirect132Integer
import Mathlib
import Theorems.hex_84.hex_7c.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_0
import Theorems.hex_ff.hex_e0.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_1
import Theorems.hex_a9.hex_56.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_2
import Theorems.hex_30.hex_12.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_3
import Theorems.hex_a3.hex_d3.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_4
import Theorems.hex_ab.hex_91.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_5
import Theorems.hex_be.hex_1b.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_6
import Theorems.hex_f7.hex_4a.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_7
import Theorems.hex_21.hex_67.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_8
import Theorems.hex_69.hex_87.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_9
import Theorems.hex_b4.hex_58.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_10
import Theorems.hex_11.hex_07.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_11
import Theorems.hex_a9.hex_52.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_12
import Theorems.hex_45.hex_55.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_13
import Theorems.hex_1a.hex_9a.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_14
import Theorems.hex_e2.hex_0c.Thm_TaoFivePrimes_rh_direct_132_gamma_panel_15
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Finset

theorem solution (i m : ℕ) (hi : i<16) (hm : m<60) :
    RHDirect132CachedRule.gamma i m =
      (RHDirect132Integer.gammaRe i m, RHDirect132Integer.gammaIm i m) := by
  interval_cases i
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_0 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_1 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_2 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_3 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_4 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_5 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_6 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_7 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_8 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_9 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_10 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_11 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_12 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_13 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_14 ⟨m,hm⟩).symm
  · exact (TaoFivePrimes.rh_direct_132_gamma_panel_15 ⟨m,hm⟩).symm
