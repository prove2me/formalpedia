-- Prove2me | Definitions.hex_01.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:43:28.646488+00:00
-- url     : https://prove2.me/theorems/01a3e92a-9aea-5a4b-ac74-9f887cfb68c7
-- title:
--   Sp Flag
-- statement:
--   Definitions and structural lemmas for Sp Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpFlag.lean

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
namespace UpperTheory.V.Loc.SpFlag
open Polynomial
variable {R E : Type} [CommRing R] [CommRing E]
def dd (c : Fin 4 → R) (i : Fin 4) : R := ∏ j ∈ Finset.univ.erase i, (c i - c j)
end UpperTheory.V.Loc.SpFlag


