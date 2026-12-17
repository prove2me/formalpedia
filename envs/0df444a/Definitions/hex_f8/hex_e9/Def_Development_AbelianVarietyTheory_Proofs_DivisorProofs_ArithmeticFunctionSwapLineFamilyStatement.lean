-- Prove2me | Definitions.hex_f8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionSwapLineFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionSwapLineFamilyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:12:03.157589+00:00
-- url     : https://prove2.me/theorems/f8e96e27-271d-5c2c-992f-4ddb2687d660
-- title:
--   Arithmetic Function Swap Line Family Statement
-- statement:
--   Definitions and structural lemmas for Arithmetic Function Swap Line Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFunctionSwapLineFamilyStatement.lean

import Mathlib
import Definitions.hex_45.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionSwapLineFamily
import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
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
open GlobalTheory.Cartier GlobalTheory.CovTest.SwapLine
open scoped Classical


