-- Prove2me | Definitions.hex_f3.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGeneratorCorrespondence
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGeneratorCorrespondence
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:08:02.604264+00:00
-- url     : https://prove2.me/theorems/f362bd8f-1a1e-533c-8d87-c300380c5a48
-- title:
--   Line Bundle Generator Correspondence
-- statement:
--   Definitions and structural lemmas for Line Bundle Generator Correspondence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineBundleGeneratorCorrespondence.lean

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_10.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CaNfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.Nfold
end GlobalTheory.CompanionTheory.Ar.Nfold


