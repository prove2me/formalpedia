-- Prove2me | solution 1 for MultitaskContracts.observation_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:49:49.30316+00:00
-- url     : https://prove2.me/submissions/75a22620-ebb2-4b24-95c0-5492e010e234

import Mathlib
import Definitions.hex_9a.hex_b5.Def_MultitaskContracts_Instance
import Definitions.hex_8f.hex_55.Def_MultitaskContracts_Instance_MMLRP
import Definitions.hex_70.hex_52.Def_MultitaskContracts_Instance_StrongestIndicator


open MultitaskContracts

theorem solution {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) (h : I.MMLRP) :
    I.StrongestIndicator := fun S Y =>
  h S Finset.univ Y Finset.univ (Finset.subset_univ S) (Finset.subset_univ Y)
