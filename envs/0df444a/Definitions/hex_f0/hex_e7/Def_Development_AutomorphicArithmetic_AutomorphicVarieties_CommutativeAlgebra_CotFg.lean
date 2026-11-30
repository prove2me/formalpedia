-- Prove2me | Definitions.hex_f0.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CotFg
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CotFg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:17:32.863551+00:00
-- url     : https://prove2.me/theorems/f0e7f2e5-e0cd-5899-870d-0bea1da956dd
-- title:
--   Cot Fg
-- statement:
--   Definitions and structural lemmas for Cot Fg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/CotFg.lean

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


