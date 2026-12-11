-- Prove2me | solution 1 for AggGameNet.Gossip.vi_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:55:08.295768+00:00
-- url     : https://prove2.me/submissions/6aace491-c413-41df-b1aa-60374ea1273c

import Mathlib
import Definitions.hex_69.hex_e7.Def_AggGameNet_Gossip_Setting
import Theorems.hex_13.hex_7e.Thm_AggGameNet_Sync_vi_exists_unique
open MeasureTheory Filter Finset
open scoped BigOperators
theorem solution {N n : ℕ} (hN : 0 < N)
    (K : Fin N → Set (AggGameNet.Sync.E n))
    (F : Fin N → AggGameNet.Sync.E n → AggGameNet.Sync.E n → AggGameNet.Sync.E n)
    (h1 : AggGameNet.Sync.Assumption1 K F) (h2 : AggGameNet.Sync.Assumption2 K F) :
    ∃ xs : Fin N → AggGameNet.Sync.E n, AggGameNet.Gossip.IsVISol K F xs ∧
      ∀ y : Fin N → AggGameNet.Sync.E n, AggGameNet.Gossip.IsVISol K F y → y = xs :=
  AggGameNet.Sync.vi_exists_unique hN K F h1 h2
