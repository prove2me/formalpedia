-- Prove2me | solution 1 for SU2Migdal.pAdd_nil_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:11:56.903884+00:00
-- url     : https://prove2.me/submissions/c10e094c-2adc-477a-bf21-00410aa41e4d

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (p : Poly) : pAdd p [] = p := by
  cases p <;> rfl
