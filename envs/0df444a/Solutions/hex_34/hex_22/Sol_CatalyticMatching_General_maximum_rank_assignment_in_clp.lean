-- Prove2me | solution 1 for CatalyticMatching.General.maximum_rank_assignment_in_clp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:04:00.040283+00:00
-- url     : https://prove2.me/submissions/616efc5e-4804-4c05-96c1-20bdd803ea17

import Definitions.hex_2c.hex_c0.Def_CMatch_MR

theorem solution : CatalyticMatching.General.InCLP CatalyticMatching.General.graphDomain
    CatalyticMatching.General.maximumRankRelation :=
  CatalyticMatching.Impl.mra_final
