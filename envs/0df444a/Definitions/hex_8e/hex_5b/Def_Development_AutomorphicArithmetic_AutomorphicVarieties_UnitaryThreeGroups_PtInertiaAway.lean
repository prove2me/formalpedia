-- Prove2me | Definitions.hex_8e.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PtInertiaAway
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_PtInertiaAway
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:10:09.929087+00:00
-- url     : https://prove2.me/theorems/8e5b1672-50cf-518a-a688-3e78cbfdac89
-- title:
--   Pt Inertia Away
-- statement:
--   Definitions and structural lemmas for Pt Inertia Away, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/PtInertiaAway.lean

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_2a.hex_56.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreTail
import Definitions.hex_e6.hex_25.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormSumLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3


