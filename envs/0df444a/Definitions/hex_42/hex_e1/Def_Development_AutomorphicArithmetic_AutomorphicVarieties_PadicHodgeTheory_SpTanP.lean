-- Prove2me | Definitions.hex_42.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpTanP
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpTanP
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:36:41.726992+00:00
-- url     : https://prove2.me/theorems/42e1d12c-7f98-5767-9e3b-6a41bda03de4
-- title:
--   Sp Tan P
-- statement:
--   Definitions and structural lemmas for Sp Tan P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpTanP.lean

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
section Core
variable {H E : Type} [Group H] [Field E]
end Core
section Loc
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
variable {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}
end Loc


