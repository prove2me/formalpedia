-- Prove2me | Definitions.hex_9d.hex_08.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
-- name    : Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ResGAppLE
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:39:27.834193+00:00
-- url     : https://prove2.me/theorems/9d0836c5-44e7-5d93-a929-7ce8590864c9
-- title:
--   Res GApp LE
-- statement:
--   Definitions and structural lemmas for Res GApp LE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ResGAppLE.lean

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
namespace ChowFormHeightComparison₂.CF
namespace PullbackComparison
variable {Y Z : Scheme.{0}} (i : Y ⟶ Z)
end PullbackComparison
open PullbackComparison
end ChowFormHeightComparison₂.CF


