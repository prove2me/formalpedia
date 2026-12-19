-- Prove2me | Definitions.hex_ee.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryInertOddPrime
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryInertOddPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T01:18:35.92893+00:00
-- url     : https://prove2.me/theorems/ee765a3c-7719-542a-9a1b-100ec15e7274
-- title:
--   Auxiliary Inert Odd Prime
-- statement:
--   Definitions and structural lemmas for Auxiliary Inert Odd Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/AuxiliaryInertOddPrime.lean

import Mathlib
import Definitions.hex_e7.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
import Definitions.hex_9d.hex_15.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PDatEx
import Definitions.hex_d7.hex_0a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_PPerfCof
import Definitions.hex_c8.hex_01.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.Gal.W2.Seed UpperTheory.Gal.Int.Geo
open UpperTheory.Gal.CertificateRingHomMap (Plc)
namespace UpperTheory.Gal.Spc.EntrywiseClass
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end UpperTheory.Gal.Spc.EntrywiseClass


