-- Prove2me | Definitions.hex_d9.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkSandwich
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkSandwich
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:41.825146+00:00
-- url     : https://prove2.me/theorems/d9efdde3-85ed-5ee6-8f2a-06e28f79f4e2
-- title:
--   Hk Sandwich
-- statement:
--   Definitions and structural lemmas for Hk Sandwich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkSandwich.lean

import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_01.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SwapOne
import Definitions.hex_80.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDedekind
import Definitions.hex_5a.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkBern
import Definitions.hex_8f.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SwapOneAlt
import Definitions.hex_d9.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDdSpec
import Definitions.hex_0d.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeEqDet
import Definitions.hex_6a.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqOneOfStrictMono
import Definitions.hex_d3.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Equiv UpperTheory.V.AlgebraTools.Hk


