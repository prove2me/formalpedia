-- Prove2me | Definitions.hex_4c.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IrrOpen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IrrOpen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:12:58.475854+00:00
-- url     : https://prove2.me/theorems/4ce09600-4648-52e2-9f3d-d49c96d14b97
-- title:
--   Irr Open
-- statement:
--   Definitions and structural lemmas for Irr Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/IrrOpen.lean

import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_ef.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DyadicCharacterPowerNeOne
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
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia
section Abstract
variable {K G : Type} [Field K] [Group G]
end Abstract


