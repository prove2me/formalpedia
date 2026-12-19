-- Prove2me | Definitions.hex_d2.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_IrrSmall
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_IrrSmall
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T16:30:36.884627+00:00
-- url     : https://prove2.me/theorems/d2377b2b-5522-5089-9110-aa37917c4d09
-- title:
--   Irr Small
-- statement:
--   Definitions and structural lemmas for Irr Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CharacteristicPolynomials/IrrSmall.lean

import Definitions.hex_5a.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdZero
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_77.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IrrNormal
import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial Matrix UpperTheory.V UpperTheory.V.HV UpperTheory.V.Alg GlobalTheory.GalOfCusp


