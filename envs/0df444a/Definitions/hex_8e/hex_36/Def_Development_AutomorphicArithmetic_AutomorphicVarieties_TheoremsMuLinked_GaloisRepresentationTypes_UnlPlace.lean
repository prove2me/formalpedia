-- Prove2me | Definitions.hex_8e.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_UnlPlace
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_UnlPlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T17:33:20.54473+00:00
-- url     : https://prove2.me/theorems/8e3646ad-665b-51b5-87a1-b17bac5fa9cc
-- title:
--   Unl Place
-- statement:
--   Definitions and structural lemmas for Unl Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/GaloisRepresentationTypes/UnlPlace.lean

import Definitions.hex_e1.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_AutP
import Definitions.hex_17.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LevBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp UpperTheory.V.Th


