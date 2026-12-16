-- Prove2me | Definitions.hex_f4.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerOriginVectorBundleStatement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerOriginVectorBundleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:48:41.832469+00:00
-- url     : https://prove2.me/theorems/f4d7c02d-d6d5-5ce4-bf42-9721f8df7cb9
-- title:
--   Tower Origin Vector Bundle Statement
-- statement:
--   Definitions and structural lemmas for Tower Origin Vector Bundle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerOriginVectorBundleStatement.lean

import Mathlib
import Definitions.hex_f5.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerOriginVectorBundle
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)


