-- Prove2me | solution 1 for CrissCrossDeletion.T03_runs_le_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:29:15.874965+00:00
-- url     : https://prove2.me/submissions/de5cc91b-5fcf-42ff-860a-3bc814cfd542

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ
import Theorems.hex_0e.hex_c9.Thm_CrissCrossDeletion_runs_cons_bounds

open CrissCrossDeletion

theorem solution (w : List Nat) : runs w ≤ w.length := by
  induction w with
  | nil => simp [runs]
  | cons a rest ih =>
    have hb := (runs_cons_bounds a rest).2
    simp only [List.length_cons]
    omega
