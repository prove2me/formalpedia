-- Prove2me | Definitions.hex_c7.hex_91.Def_Development_WeilBound_CoreStatements_NefModelVolumes_InjectivityWeightSections
-- name    : Development_WeilBound_CoreStatements_NefModelVolumes_InjectivityWeightSections
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:47:12.23993+00:00
-- url     : https://prove2.me/theorems/c79164db-a01e-554d-b94f-c1ac4a775bd7
-- title:
--   Injectivity Weight Sections
-- statement:
--   Definitions and structural lemmas for Injectivity Weight Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/InjectivityWeightSections.lean

import Definitions.hex_d2.hex_a5.Def_Development_WeilBound_CoreStatements_NefModelVolumes_NormGenValLe
import Definitions.hex_93.hex_36.Def_Development_WeilBound_CoreStatements_NefModelVolumes_WeightSectionBasisBound
import Definitions.hex_c8.hex_2b.Def_Development_WeilBound_CoreStatements_NefModelVolumes_InjectivityWeightSectionsOf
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


