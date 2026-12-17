-- Prove2me | Definitions.hex_98.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietySmoothOverRat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietySmoothOverRat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:45:13.771088+00:00
-- url     : https://prove2.me/theorems/98951dc4-b6a0-53ea-86b2-bec245b9db77
-- title:
--   Flag Variety Smooth Over Rat
-- statement:
--   Definitions and structural lemmas for Flag Variety Smooth Over Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietySmoothOverRat.lean

import Mathlib
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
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
open CategoryTheory.Limits
namespace GlobalTheory.FlagQ
end GlobalTheory.FlagQ


