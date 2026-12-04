-- Prove2me | Definitions.hex_e9.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SchurTwistHolds
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SchurTwistHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T19:18:39.608354+00:00
-- url     : https://prove2.me/theorems/e9c01559-b003-59e4-bb7e-e325e0adf689
-- title:
--   Schur Twist Holds
-- statement:
--   Definitions and structural lemmas for Schur Twist Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SchurTwistHolds.lean

import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_a9.hex_30.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchurTwistHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published


