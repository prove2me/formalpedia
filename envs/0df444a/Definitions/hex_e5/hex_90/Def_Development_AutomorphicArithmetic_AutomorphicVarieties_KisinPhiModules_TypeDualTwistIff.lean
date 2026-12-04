-- Prove2me | Definitions.hex_e5.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_KisinPhiModules_TypeDualTwistIff
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_KisinPhiModules_TypeDualTwistIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T03:45:17.272186+00:00
-- url     : https://prove2.me/theorems/e590a278-529d-5cba-b147-1f410d22fa31
-- title:
--   Type Dual Twist Iff
-- statement:
--   Definitions and structural lemmas for Type Dual Twist Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/KisinPhiModules/TypeDualTwistIff.lean

import Definitions.hex_a8.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_TypeSt
import Definitions.hex_ae.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.Loc UpperTheory.V.Lit
section
open TensorProduct GlobalTheory.Pst Polynomial Matrix
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {B : Type} [CommRing B] [Algebra ℚ_[l] B]
end


