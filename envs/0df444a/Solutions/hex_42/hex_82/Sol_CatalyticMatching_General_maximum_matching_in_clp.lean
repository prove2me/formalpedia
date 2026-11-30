-- Prove2me | solution 1 for CatalyticMatching.General.maximum_matching_in_clp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:02:56.114176+00:00
-- url     : https://prove2.me/submissions/f7dfeee2-fc22-47dd-bfe4-683b745cba95

import Definitions.hex_22.hex_6e.Def_CMatch_MAIN

theorem solution : CatalyticMatching.General.InCLP CatalyticMatching.General.graphDomain
    CatalyticMatching.General.maximumMatchingRelation :=
  CatalyticMatching.Impl.maximum_matching_final
