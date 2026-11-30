-- Prove2me | Definitions.hex_a5.hex_d0.Def_PHigherOrder_PHarmNormalize
-- name    : PHigherOrder_PHarmNormalize
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T20:15:35.854539+00:00
-- url     : https://prove2.me/theorems/a5d0810a-abfd-44eb-8a10-9e69faac133d
-- title:
--   PHarm Normalize
-- statement:
--   Definitions and structural lemmas for PHarm Normalize, from na0b and contributors's pinned Higher-order estimates for planar p-harmonic functions under the stated hypotheses development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/na0b/phigherorder-lean/blob/1ab3890a96c86ab99822d51d99058a81269c2262/PHigherOrder/PHarmNormalize.lean

import Definitions.hex_42.hex_b8.Def_PHigherOrder_IsPHarm
import Definitions.hex_eb.hex_b4.Def_PHigherOrder_TestFunctionGradientIntegral
import Definitions.hex_52.hex_e0.Def_PHigherOrder_AffineTestFunctionPullback
import Definitions.hex_a8.hex_d9.Def_PHigherOrder_VanishingOffTsupport
import Definitions.hex_b5.hex_c4.Def_PHigherOrder_NormalizedWeakGradient
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Theorems.hex_b5.hex_11.Thm_AffineTestFunctionPullback
import Theorems.hex_8a.hex_11.Thm_NormalizedWeakGradient
import Theorems.hex_41.hex_32.Thm_TestFunctionGradientIntegral
import Theorems.hex_7f.hex_a8.Thm_VanishingOffTsupport

set_option autoImplicit false
set_option linter.unusedVariables false


