-- Prove2me | Definitions.hex_27.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RigEig
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RigEig
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:40:31.400486+00:00
-- url     : https://prove2.me/theorems/274580e2-19e8-5be7-9423-0b75c46ca2db
-- title:
--   Rig Eig
-- statement:
--   Definitions and structural lemmas for Rig Eig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RigEig.lean

import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_9f.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RigSep
import Definitions.hex_b0.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CzBasic
import Definitions.hex_eb.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia


