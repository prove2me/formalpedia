-- Prove2me | Definitions.hex_93.hex_36.Def_Development_WeilBound_CoreStatements_NefModelVolumes_WeightSectionBasisBound
-- name    : Development_WeilBound_CoreStatements_NefModelVolumes_WeightSectionBasisBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:24:09.059485+00:00
-- url     : https://prove2.me/theorems/9336ec15-287e-5adc-bbe9-552553d7b526
-- title:
--   Weight Section Basis Bound
-- statement:
--   Definitions and structural lemmas for Weight Section Basis Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/WeightSectionBasisBound.lean

import Definitions.hex_73.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FiniteTypeSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)


