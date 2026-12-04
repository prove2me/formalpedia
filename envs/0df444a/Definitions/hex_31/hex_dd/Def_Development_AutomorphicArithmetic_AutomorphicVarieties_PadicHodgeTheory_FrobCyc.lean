-- Prove2me | Definitions.hex_31.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobCyc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobCyc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:48:43.946473+00:00
-- url     : https://prove2.me/theorems/31dd6cb4-cff5-5a97-aec3-e3064ce43c93
-- title:
--   Frob Cyc
-- statement:
--   Definitions and structural lemmas for Frob Cyc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FrobCyc.lean

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_39.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IqBasic
import Definitions.hex_21.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology


