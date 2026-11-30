-- Prove2me | Definitions.hex_dd.hex_97.Def_PHigherOrder_DifferentiatedEqn
-- name    : PHigherOrder_DifferentiatedEqn
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T20:17:15.486991+00:00
-- url     : https://prove2.me/theorems/dd97ec5e-ebb0-4937-a11b-b9e838a64483
-- title:
--   Differentiated Eqn
-- statement:
--   Definitions and structural lemmas for Differentiated Eqn, from na0b and contributors's pinned Higher-order estimates for planar p-harmonic functions under the stated hypotheses development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/na0b/phigherorder-lean/blob/1ab3890a96c86ab99822d51d99058a81269c2262/PHigherOrder/DifferentiatedEqn.lean

import Definitions.hex_42.hex_b8.Def_PHigherOrder_IsPHarm
import Definitions.hex_c0.hex_e6.Def_PHigherOrder_FluxJacobianElliptic
import Definitions.hex_3d.hex_59.Def_PHigherOrder_IsLinearDivSol
import Definitions.hex_f8.hex_1d.Def_PHigherOrder_ClassicalGradIsWeakGrad
import Definitions.hex_f4.hex_ce.Def_PHigherOrder_DirectionalIntegrationByParts
import Theorems.hex_da.hex_85.Thm_ClassicalGradIsWeakGrad
import Theorems.hex_fa.hex_91.Thm_DirectionalIntegrationByParts
import Theorems.hex_0d.hex_da.Thm_FluxJacobianElliptic

set_option autoImplicit false


