-- Prove2me | Definitions.hex_51.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DimensionPlusFlagCount
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DimensionPlusFlagCount
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:57:45.42949+00:00
-- url     : https://prove2.me/theorems/516e78fd-c6f2-531e-97e1-4dc50fc58dad
-- title:
--   Dimension Plus Flag Count
-- statement:
--   Definitions and structural lemmas for Dimension Plus Flag Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DimensionPlusFlagCount.lean

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_02.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AddJFintype
import Definitions.hex_08.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbeddingInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagStep
namespace GlobalTheory.CompanionTheory.Ar.FlagStep
end GlobalTheory.CompanionTheory.Ar.FlagStep


