-- Prove2me | Definitions.hex_55.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsTorusLiftToNilpotentThickening
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsTorusLiftToNilpotentThickening
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:58:39.70167+00:00
-- url     : https://prove2.me/theorems/55bd36d4-bf04-5bc8-b9ac-bb43985c83c2
-- title:
--   Exists Torus Lift To Nilpotent Thickening
-- statement:
--   Definitions and structural lemmas for Exists Torus Lift To Nilpotent Thickening, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsTorusLiftToNilpotentThickening.lean

import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_d9.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsUniqueUnramifiedCocycleFrobeniusValue
import Definitions.hex_f6.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobDense
import Definitions.hex_39.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IqBasic
import Mathlib.RingTheory.Nilpotent.Exp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module Topology UpperTheory.V.Loc UpperTheory.V.U3
namespace UpperTheory.V.Loc.TorusExponentialLift
open IsNilpotent
end UpperTheory.V.Loc.TorusExponentialLift


