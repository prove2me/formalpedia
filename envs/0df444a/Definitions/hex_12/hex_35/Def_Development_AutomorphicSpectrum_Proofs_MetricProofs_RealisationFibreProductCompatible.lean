-- Prove2me | Definitions.hex_12.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationFibreProductCompatible
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationFibreProductCompatible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:37:12.369175+00:00
-- url     : https://prove2.me/theorems/1235b1cd-5bdf-5882-9ef7-a845fef0c950
-- title:
--   Realisation Fibre Product Compatible
-- statement:
--   Definitions and structural lemmas for Realisation Fibre Product Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RealisationFibreProductCompatible.lean

import Mathlib
import Definitions.hex_86.hex_05.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HSamesing
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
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
namespace GlobalTheory.CompanionTheory.Ar.Cmp
end GlobalTheory.CompanionTheory.Ar.Cmp


