-- Prove2me | Definitions.hex_02.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerPow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:15:11.218173+00:00
-- url     : https://prove2.me/theorems/02c6389c-c34f-58f4-af42-4587e84aa5eb
-- title:
--   Ker Pow
-- statement:
--   Definitions and structural lemmas for Ker Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/KerPow.lean

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_1a.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PartSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
section
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {X : Type} [AddCommGroup X]
end


