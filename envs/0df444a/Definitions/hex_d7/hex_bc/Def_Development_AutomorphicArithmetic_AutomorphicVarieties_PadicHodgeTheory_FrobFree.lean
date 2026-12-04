-- Prove2me | Definitions.hex_d7.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobFree
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobFree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:31.864084+00:00
-- url     : https://prove2.me/theorems/d7bcb63b-45b7-55ce-9559-4a692a81411e
-- title:
--   Frob Free
-- statement:
--   Definitions and structural lemmas for Frob Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FrobFree.lean

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_f6.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobDense
import Definitions.hex_68.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RootEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology


