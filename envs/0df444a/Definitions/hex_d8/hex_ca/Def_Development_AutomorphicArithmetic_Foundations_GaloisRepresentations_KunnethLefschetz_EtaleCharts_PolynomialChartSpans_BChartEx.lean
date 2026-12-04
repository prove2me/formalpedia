-- Prove2me | Definitions.hex_d8.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BChartEx
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BChartEx
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:07:18.503789+00:00
-- url     : https://prove2.me/theorems/d8cabe12-9d12-54f8-a607-01b036ba9349
-- title:
--   BChart Ex
-- statement:
--   Definitions and structural lemmas for BChart Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/BChartEx.lean

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_c1.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupFlatBaseChange
import Definitions.hex_a5.hex_f4.Def_Development_AutomorphicArithmetic_WhittakerHecke_SurjectiveEvalCoordBlowupSubstPushoutOfFlat
import Definitions.hex_bd.hex_b0.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsAffineBlowupCoordinateChartCover
import Definitions.hex_25.hex_02.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsAffineOpenImagePullbackOpenImmersionChart
import Definitions.hex_65.hex_46.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdealSheafComapEqSpecIdealSheafOfEqMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open FunctorialResolution.Blowup FunctorialResolution.EmbeddedResolution


