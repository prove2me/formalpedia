-- Prove2me | solution 1 for Airr_8SKAEV.char3_tq_val2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:51:01.313032+00:00
-- url     : https://prove2.me/submissions/96971dc9-1de0-4003-91d7-22d32f3ef876

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV
import Theorems.hex_4c.hex_02.Thm_Airr_8SKAEV_pow3_even_dvd_81
import Theorems.hex_3a.hex_7f.Thm_Airr_8SKAEV_pow3_even_ge_81
import Theorems.hex_e5.hex_99.Thm_Airr_8SKAEV_pow3_even_mod4

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 2) :
    let q := 3 ^ (2 * s)
    4 ∣ (q - 9) ∧ 9 ∣ ((q - 9) / 4) ∧ ¬ (27 ∣ ((q - 9) / 4)) := by
  intro q
  have hq : q ≥ 81 := pow3_even_ge_81 s hs
  have h81 : 81 ∣ q := pow3_even_dvd_81 s hs
  have hm4 : q % 4 = 1 := pow3_even_mod4 s
  have h4 : 4 ∣ (q - 9) := by omega
  rcases h81 with ⟨k, hk⟩
  have hq_eq : q = 81 * k := hk
  have hk_ge : k ≥ 1 := by omega
  have hk_m4 : k % 4 = 1 := by omega
  have hdiv : (q - 9) / 4 = 9 * ((9 * k - 1) / 4) := by omega
  have hn27 : ¬ (27 ∣ ((q - 9) / 4)) := by
    rw [hdiv]
    intro h
    rcases h with ⟨m, hm⟩
    have hm1 : (9 * k - 1) / 4 = 3 * m := by omega
    omega
  exact ⟨h4, ⟨(9 * k - 1) / 4, hdiv⟩, hn27⟩
