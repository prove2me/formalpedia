-- Prove2me | Definitions.hex_7a.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBernRel
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBernRel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:14:45.89129+00:00
-- url     : https://prove2.me/theorems/7a45cb79-0aa5-58a6-a1ea-fe5cfc1c0b42
-- title:
--   Iw Bern Rel
-- statement:
--   Definitions and structural lemmas for Iw Bern Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwBernRel.lean

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_05.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBernDom
import Definitions.hex_bc.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwSimpleQuad
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools


