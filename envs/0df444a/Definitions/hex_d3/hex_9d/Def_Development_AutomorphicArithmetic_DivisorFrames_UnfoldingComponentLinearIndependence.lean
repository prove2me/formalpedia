-- Prove2me | Definitions.hex_d3.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_UnfoldingComponentLinearIndependence
-- name    : Development_AutomorphicArithmetic_DivisorFrames_UnfoldingComponentLinearIndependence
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:48:39.518579+00:00
-- url     : https://prove2.me/theorems/d39d588e-9ade-5d3d-8f1b-c85960eeee60
-- title:
--   Unfolding Component Linear Independence
-- statement:
--   Definitions and structural lemmas for Unfolding Component Linear Independence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnfoldingComponentLinearIndependence.lean

import Mathlib
import Definitions.hex_2d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionQuotientOfContinuousReading
import Definitions.hex_71.hex_22.Def_Development_AutomorphicArithmetic_DivisorFrames_UnfoldingChartLinearIndependence
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi


