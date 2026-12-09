-- Prove2me | solution 1 for WoodallTropicalFarkas.tait_parity_odd_cycle_rainbow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:55:47.1855+00:00
-- url     : https://prove2.me/submissions/d415c7fb-1d9a-457b-a77e-16468377dfec

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (e1 e2 e3 : Nat)
    (h12 : e1 % 2 = e2 % 2)
    (h23 : e2 % 2 = e3 % 2)
    (hodd : (e1 + e2 + e3) % 2 = 1) :
    e1 >= 1 /\ e2 >= 1 /\ e3 >= 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega
