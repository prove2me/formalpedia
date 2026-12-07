-- Prove2me | Definitions.hex_70.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_ClopenExt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_ClopenExt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:55:44.134728+00:00
-- url     : https://prove2.me/theorems/70aef52d-ab58-5a5e-9f7a-d6eb699e469f
-- title:
--   Clopen Ext
-- statement:
--   Definitions and structural lemmas for Clopen Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/FiniteEtaleClopen/ClopenExt.lean

import Definitions.hex_36.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_ClopenExtAlt
import Definitions.hex_4d.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_StalkDom
import Definitions.hex_cf.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_GenDense
import Definitions.hex_a6.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FiniteEtaleClopen_GenRange
import Definitions.hex_20.hex_76.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_IrreducibleComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open GlobalTheory.GalV (HTower)
open UpperTheory.Gal.Int.Geo UpperTheory.Gal.Int.Geo.Cut


