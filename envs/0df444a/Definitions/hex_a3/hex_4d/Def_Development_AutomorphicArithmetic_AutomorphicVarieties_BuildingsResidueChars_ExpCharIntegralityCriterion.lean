-- Prove2me | Definitions.hex_a3.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExpCharIntegralityCriterion
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExpCharIntegralityCriterion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:51:17.062897+00:00
-- url     : https://prove2.me/theorems/a34d1cc2-4fa2-5b70-9450-432bde51c5a7
-- title:
--   Exp Char Integrality Criterion
-- statement:
--   Definitions and structural lemmas for Exp Char Integrality Criterion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExpCharIntegralityCriterion.lean

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EcField
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ValuativeRel IsLocalRing UpperTheory.V
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


