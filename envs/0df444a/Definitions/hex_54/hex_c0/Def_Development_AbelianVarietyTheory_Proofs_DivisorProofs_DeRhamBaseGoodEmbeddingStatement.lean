-- Prove2me | Definitions.hex_54.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamBaseGoodEmbeddingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamBaseGoodEmbeddingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:08:44.803482+00:00
-- url     : https://prove2.me/theorems/54c0a3ae-03a2-5cd0-b15f-bba9677cf2d9
-- title:
--   De Rham Base Good Embedding Statement
-- statement:
--   Definitions and structural lemmas for De Rham Base Good Embedding Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamBaseGoodEmbeddingStatement.lean

import Mathlib
import Definitions.hex_80.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamBaseGoodEmbedding
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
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
open GlobalTheory.CovTestDR GlobalTheory.VdmRec


