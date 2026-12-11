-- Prove2me | solution 2 for SLkWildCore.sl2_below_30_strictly_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:23:31.09009+00:00
-- url     : https://prove2.me/submissions/b0c12fbf-6bf9-48f2-a54b-ecc938df0f2f

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution : checkAllNBelow30 = true := by decide
