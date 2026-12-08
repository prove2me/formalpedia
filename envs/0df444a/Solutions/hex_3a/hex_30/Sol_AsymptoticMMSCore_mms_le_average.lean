-- Prove2me | solution 1 for AsymptoticMMSCore.mms_le_average
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:47:00.262243+00:00
-- url     : https://prove2.me/submissions/3d4ab38c-864a-4a79-9e86-936f8f098542

import Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75
import Theorems.hex_d5.hex_79.Thm_AsymptoticMMSCore_sumFin_const
import Theorems.hex_98.hex_17.Thm_AsymptoticMMSCore_sumFin_le_sumFin

open AsymptoticMMSCore

theorem solution {n : Nat} (v : Fin n → Int) (mu : Int)
    (hmin : ∀ i : Fin n, mu ≤ v i) :
    (n : Int) * mu ≤ sumFin v := by
  rw [← sumFin_const n mu]
  exact sumFin_le_sumFin _ v hmin
