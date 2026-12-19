-- Prove2me | Definitions.hex_d4.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ValIntLe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ValIntLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T15:56:17.201671+00:00
-- url     : https://prove2.me/theorems/d492415a-7266-579c-8eb9-34e423210df6
-- title:
--   Val Int Le
-- statement:
--   Definitions and structural lemmas for Val Int Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/ValIntLe.lean

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_2b.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_UnramIff
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_IneAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Base UpperTheory.V.Pr
section
variable {Ω : Type} [Field Ω]
variable [CharZero Ω] [IsAlgClosure ℚ Ω]
end


