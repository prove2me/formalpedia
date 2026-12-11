-- Prove2me | solution 2 for DiamondRigidity.i33_interior_extremal_saturated
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:47:21.668977+00:00
-- url     : https://prove2.me/submissions/274270a0-39ea-4f65-9fd4-4c5641c93347

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : isDiamondSaturated2D 3 3 I33 = true := rfl
