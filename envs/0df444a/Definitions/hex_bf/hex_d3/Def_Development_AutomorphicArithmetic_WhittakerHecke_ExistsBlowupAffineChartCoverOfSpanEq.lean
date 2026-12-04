-- Prove2me | Definitions.hex_bf.hex_d3.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsBlowupAffineChartCoverOfSpanEq
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_ExistsBlowupAffineChartCoverOfSpanEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:48:07.647414+00:00
-- url     : https://prove2.me/theorems/bfd33e8e-97de-52c3-ac2b-b17380026a18
-- title:
--   Exists Blowup Affine Chart Cover Of Span Eq
-- statement:
--   Definitions and structural lemmas for Exists Blowup Affine Chart Cover Of Span Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsBlowupAffineChartCoverOfSpanEq.lean

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_ef.hex_08.Def_Development_AutomorphicArithmetic_WhittakerHecke_SurjectiveEvalBlowupChartOfSpanEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor FunctorialResolution.Blowup
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra


