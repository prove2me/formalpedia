-- Prove2me | Definitions.hex_e3.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PProjLev
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PProjLev
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:16:15.379562+00:00
-- url     : https://prove2.me/theorems/e353cb9e-3639-5f5d-a069-9d920396f9c1
-- title:
--   PProj Lev
-- statement:
--   Definitions and structural lemmas for PProj Lev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/PrimeLevelLocalization/PProjLev.lean

import Definitions.hex_88.hex_34.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_StGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.CertificateRingHomMap (GUf Plc)
open UpperTheory.Gal.W2.Seed (Arith Setup)
open UpperTheory.Gal.Int.Geo UpperTheory.Gal.Int.Geo.Pl


