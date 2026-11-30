-- Prove2me | Definitions.hex_fd.hex_97.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsUnitChartCoordAndHomogeneousChartTransition
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_IsUnitChartCoordAndHomogeneousChartTransition
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:04:47.909144+00:00
-- url     : https://prove2.me/theorems/fd97c523-f5c0-5fcd-940f-6281e91a985e
-- title:
--   Is Unit Chart Coord And Homogeneous Chart Transition
-- statement:
--   Definitions and structural lemmas for Is Unit Chart Coord And Homogeneous Chart Transition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IsUnitChartCoordAndHomogeneousChartTransition.lean

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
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


