-- Prove2me | solution 1 for P06_CanonicalANDEncodingWidthComparison
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:52:44.818109+00:00
-- url     : https://prove2.me/submissions/d7021e60-f8f3-46ac-82dd-a5746ee26ebd

import Definitions.hex_51.hex_3b.Def_P06_PairWidthComparisonModel
import Theorems.hex_0b.hex_4d.Thm_P06_ANDEncodingIncidenceTreewidthBound
import Theorems.hex_96.hex_c1.Thm_P06_LocalANDIncidenceUpperBound

open TreewidthEncoding MarkedIncidence PairLocal

universe u v w z k

theorem solution : PairWidthComparison.Statement.{u,v,w,z,k} := by
  classical
  intro V E W C I _ _ _ _ _ _ _ _ _ _ s t input output encoded hi ho he D
  obtain ⟨T, ft, dt, graphD, h20, _⟩ :=
    P06_ANDEncodingIncidenceTreewidthBound s t input output encoded hi ho he D
  obtain ⟨T', ft', dt', localD, hw⟩ :=
    P06_LocalANDIncidenceUpperBound.{u,v,0}.2 s t graphD
  refine ⟨T', ft', dt', localD, ?_, P06_LocalANDIncidenceUpperBound.{u,v,0}.1 s t |>.2.2⟩
  exact hw.trans (max_le h20 (by omega))

#print axioms solution
