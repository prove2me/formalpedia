-- Prove2me | Definitions.hex_de.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsDecompositionFieldFrobeniusData
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsDecompositionFieldFrobeniusData
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:58:05.330489+00:00
-- url     : https://prove2.me/theorems/de78d0b0-0c7e-5424-9fd0-45068e556337
-- title:
--   Exists Decomposition Field Frobenius Data
-- statement:
--   Definitions and structural lemmas for Exists Decomposition Field Frobenius Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsDecompositionFieldFrobeniusData.lean

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_44.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DecGen
import Definitions.hex_40.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_IneFixRoots
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Definitions.hex_3f.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DfExistsPrime
import Definitions.hex_52.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfKernel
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
section SlopeTestRemainingChoices
open Formalism.GaloisCohomology
end SlopeTestRemainingChoices


