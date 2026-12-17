-- Prove2me | Definitions.hex_da.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelSmoothFlagHeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelSmoothFlagHeightStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:43:06.355481+00:00
-- url     : https://prove2.me/theorems/dab37c69-0d24-5628-895d-b9678704d63b
-- title:
--   Arithmetic Model Smooth Flag Height Statement
-- statement:
--   Definitions and structural lemmas for Arithmetic Model Smooth Flag Height Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticModelSmoothFlagHeightStatement.lean

import Mathlib
import Definitions.hex_3c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelSmoothFlagHeight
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


