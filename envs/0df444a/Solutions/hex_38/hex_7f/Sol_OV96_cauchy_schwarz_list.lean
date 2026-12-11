-- Prove2me | solution 1 for OV96.cauchy_schwarz_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:16:25.320521+00:00
-- url     : https://prove2.me/submissions/7178887f-84d6-4d4f-92c2-a95bc4c7d9df

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Theorems.hex_cd.hex_bc.Thm_OV96_lagrange_step
import Theorems.hex_3b.hex_94.Thm_OV96_sumSqFst_nonneg
import Theorems.hex_cc.hex_dd.Thm_OV96_sumSqSnd_nonneg

open OV96

theorem solution (xs : List (Int × Int)) :
    (sumDot xs) * (sumDot xs) ≤ (sumSqFst xs) * (sumSqSnd xs) := by
  induction xs with
  | nil => simp only [sumDot, sumSqFst, sumSqSnd]; omega
  | cons p tl ih =>
    rcases p with ⟨u, v⟩
    simp only [sumDot, sumSqFst, sumSqSnd]
    exact lagrange_step u v (sumSqFst tl) (sumSqSnd tl) (sumDot tl) ih
      (sumSqFst_nonneg tl) (sumSqSnd_nonneg tl)
