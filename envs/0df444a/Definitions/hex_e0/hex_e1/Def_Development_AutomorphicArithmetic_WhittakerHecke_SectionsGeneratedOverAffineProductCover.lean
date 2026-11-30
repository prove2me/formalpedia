-- Prove2me | Definitions.hex_e0.hex_e1.Def_Development_AutomorphicArithmetic_WhittakerHecke_SectionsGeneratedOverAffineProductCover
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_SectionsGeneratedOverAffineProductCover
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:05:10.563218+00:00
-- url     : https://prove2.me/theorems/e0e1bf09-b56c-5e70-a03a-3fb73c9b9e95
-- title:
--   Sections Generated Over Affine Product Cover
-- statement:
--   Definitions and structural lemmas for Sections Generated Over Affine Product Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SectionsGeneratedOverAffineProductCover.lean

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


