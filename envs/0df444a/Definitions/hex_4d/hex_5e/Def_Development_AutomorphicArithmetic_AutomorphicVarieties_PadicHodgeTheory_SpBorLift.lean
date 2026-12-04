-- Prove2me | Definitions.hex_4d.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpBorLift
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpBorLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:25:52.258479+00:00
-- url     : https://prove2.me/theorems/4d5ee170-2e3c-5cc7-afdc-0f242ff6c3e7
-- title:
--   Sp Bor Lift
-- statement:
--   Definitions and structural lemmas for Sp Bor Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpBorLift.lean

import Definitions.hex_71.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateRat
import Definitions.hex_26.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MapRepApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc Topology
namespace UpperTheory.V.Loc.SpBor
open UpperTheory.V.GradeZeroInterpolatingElement Matrix
variable {B B' : Type} [CommRing B] [CommRing B']
def bor (α β u a b c d : B) : M4 B :=
  !![α * α * β * u, a * (α * β * u), c * (α * u), d * u;
     0, α * β * u, b * (α * u), (c - a * b) * u;
     0, 0, α * u, -a * u;
     0, 0, 0, u]
end UpperTheory.V.Loc.SpBor


