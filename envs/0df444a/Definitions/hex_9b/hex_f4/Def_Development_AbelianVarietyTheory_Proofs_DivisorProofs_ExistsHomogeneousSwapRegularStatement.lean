-- Prove2me | Definitions.hex_9b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousSwapRegularStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousSwapRegularStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T02:03:00.963392+00:00
-- url     : https://prove2.me/theorems/9bf4b117-0248-55c7-b1b8-a0f1a8f31e3b
-- title:
--   Exists Homogeneous Swap Regular Statement
-- statement:
--   Definitions and structural lemmas for Exists Homogeneous Swap Regular Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomogeneousSwapRegularStatement.lean

import Mathlib
import Definitions.hex_88.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousSwapRegular
import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical


