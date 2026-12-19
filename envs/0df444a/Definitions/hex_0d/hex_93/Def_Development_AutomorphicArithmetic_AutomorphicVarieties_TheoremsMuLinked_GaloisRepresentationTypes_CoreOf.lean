-- Prove2me | Definitions.hex_0d.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_CoreOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_CoreOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T17:21:33.806962+00:00
-- url     : https://prove2.me/theorems/0d933858-824b-54b3-bb8c-3c51e5970001
-- title:
--   Core Of
-- statement:
--   Definitions and structural lemmas for Core Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/CoreOf.lean

import Definitions.hex_5a.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdZero
import Definitions.hex_05.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdVan2
import Definitions.hex_43.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_RegDet
import Definitions.hex_b4.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_PolNorm
import Definitions.hex_1c.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_RedBChiComap
import Definitions.hex_d1.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_EpsDec
import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_RelKill
import Definitions.hex_a7.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LocCFTAll
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial Matrix UpperTheory.V UpperTheory.V.HV UpperTheory.V.Alg GlobalTheory.GalOfCusp


