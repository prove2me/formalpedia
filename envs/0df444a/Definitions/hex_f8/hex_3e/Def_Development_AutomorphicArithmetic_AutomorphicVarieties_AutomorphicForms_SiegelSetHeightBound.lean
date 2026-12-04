-- Prove2me | Definitions.hex_f8.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetHeightBound
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetHeightBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T13:41:41.162144+00:00
-- url     : https://prove2.me/theorems/f83e3b74-dca3-53e4-89a6-c935c4d4b86f
-- title:
--   Siegel Set Height Bound
-- statement:
--   Definitions and structural lemmas for Siegel Set Height Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelSetHeightBound.lean

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_20.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicNormVecMulGeOfHeight
import Definitions.hex_b7.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicNormDetLeHeightPow
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb
open GroundTheory.Global GroundTheory.Global.IdeleGroup


