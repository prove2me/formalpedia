-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.mul_pair_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:53:42.918435+00:00
-- url     : https://prove2.me/submissions/2cc64d85-c959-491b-96a8-00fab03f365b

import Mathlib
import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by ring
