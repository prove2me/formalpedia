-- Prove2me | Definitions.hex_3b.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_CrossOfRel
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_CrossOfRel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:07:43.395074+00:00
-- url     : https://prove2.me/theorems/3bc92501-4601-56d0-bf3c-39fcdce7faef
-- title:
--   Cross Of Rel
-- statement:
--   Definitions and structural lemmas for Cross Of Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/CrossOfRel.lean

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_ad.hex_f3.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsHomogeneousGeneratorsIdealSheafClosedImmer
import Definitions.hex_bf.hex_d3.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsBlowupAffineChartCoverOfSpanEq
import Definitions.hex_4b.hex_7b.Def_Development_AutomorphicArithmetic_WhittakerHecke_CechCocycleLineBundle
import Definitions.hex_e0.hex_e1.Def_Development_AutomorphicArithmetic_WhittakerHecke_SectionsGeneratedOverAffineProductCover
import Definitions.hex_fd.hex_97.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsUnitChartCoordAndHomogeneousChartTransition
import Definitions.hex_e7.hex_ba.Def_Development_AutomorphicArithmetic_WhittakerHecke_RestrictMemNonZeroDivisorsOfIsAffineOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor FunctorialResolution.Blowup
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace UpperTheory.Gal.KunnethLefschetz.G
end UpperTheory.Gal.KunnethLefschetz.G


