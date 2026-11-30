-- Prove2me | Definitions.hex_42.hex_8e.Def_PHigherOrder_ApproxFiniteCase
-- name    : PHigherOrder_ApproxFiniteCase
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T20:35:11.001935+00:00
-- url     : https://prove2.me/theorems/428e6caf-faf7-4b94-af3f-302e26d3d235
-- title:
--   Approx Finite Case
-- statement:
--   Definitions and structural lemmas for Approx Finite Case, from na0b and contributors's pinned Higher-order estimates for planar p-harmonic functions under the stated hypotheses development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/na0b/phigherorder-lean/blob/1ab3890a96c86ab99822d51d99058a81269c2262/PHigherOrder/ApproxFiniteCase.lean

import Definitions.hex_80.hex_c2.Def_PHigherOrder_IMRegularityInput
import Definitions.hex_f4.hex_c8.Def_PHigherOrder_Noncritical
import Definitions.hex_a5.hex_d0.Def_PHigherOrder_PHarmNormalize
import Definitions.hex_30.hex_33.Def_PHigherOrder_TaylorPolyDeriv
import Definitions.hex_27.hex_04.Def_PHigherOrder_TaylorPolyFarBound
import Definitions.hex_00.hex_fe.Def_PHigherOrder_TaylorPolyRescale
import Definitions.hex_bc.hex_01.Def_PHigherOrder_TaylorRemainder
import Theorems.hex_8d.hex_de.Thm_Noncritical
import Theorems.hex_6f.hex_69.Thm_PHarmNormalize
import Theorems.hex_29.hex_49.Thm_TaylorPolyDeriv
import Theorems.hex_2a.hex_b5.Thm_TaylorPolyFarBound
import Theorems.hex_34.hex_af.Thm_TaylorPolyRescale
import Theorems.hex_1e.hex_9a.Thm_TaylorRemainder

set_option autoImplicit false


