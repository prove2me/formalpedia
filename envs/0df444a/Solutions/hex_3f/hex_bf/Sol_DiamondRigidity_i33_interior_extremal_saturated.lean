-- Prove2me | solution 1 for DiamondRigidity.i33_interior_extremal_saturated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:43:05.654022+00:00
-- url     : https://prove2.me/submissions/49023a9e-cbff-4f21-b7e5-0e22ed0e004c

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : isDiamondSaturated2D 3 3 I33 = true := by decide
