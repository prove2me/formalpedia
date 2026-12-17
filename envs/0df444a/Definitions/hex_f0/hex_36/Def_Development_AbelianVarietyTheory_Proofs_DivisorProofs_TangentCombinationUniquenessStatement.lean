-- Prove2me | Definitions.hex_f0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationUniquenessStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationUniquenessStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:01:08.466845+00:00
-- url     : https://prove2.me/theorems/f036980a-5650-5db6-9c14-560723d0cbd6
-- title:
--   Tangent Combination Uniqueness Statement
-- statement:
--   Definitions and structural lemmas for Tangent Combination Uniqueness Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentCombinationUniquenessStatement.lean

import Mathlib
import Definitions.hex_58.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationUniqueness
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase


