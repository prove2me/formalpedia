-- Prove2me | Definitions.hex_ef.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_MatIrrOpenGd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_MatIrrOpenGd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T23:05:51.270292+00:00
-- url     : https://prove2.me/theorems/efc163ce-c38b-52af-8c0e-9d122fcac5a3
-- title:
--   Mat Irr Open Gd
-- statement:
--   Definitions and structural lemmas for Mat Irr Open Gd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/MatIrrOpenGd.lean

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_15.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SingleMemSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
section SlopeTestRemainingChoices
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.UnitaryThreeInertia
section Abstract
variable {K G : Type} [Field K] [Group G]
end Abstract
end SlopeTestRemainingChoices
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V


