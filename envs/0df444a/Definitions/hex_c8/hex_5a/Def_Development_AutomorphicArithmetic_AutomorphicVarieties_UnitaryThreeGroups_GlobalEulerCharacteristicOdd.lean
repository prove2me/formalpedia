-- Prove2me | Definitions.hex_c8.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GlobalEulerCharacteristicOdd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GlobalEulerCharacteristicOdd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:02:43.395495+00:00
-- url     : https://prove2.me/theorems/c85a0b5b-400f-5017-96b2-2091a53ec5bc
-- title:
--   Global Euler Characteristic Odd
-- statement:
--   Definitions and structural lemmas for Global Euler Characteristic Odd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/GlobalEulerCharacteristicOdd.lean

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
import Definitions.hex_79.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GlobalCohomologyFiniteSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3


