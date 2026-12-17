-- Prove2me | Definitions.hex_96.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightFourthStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightFourthStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:37:15.826485+00:00
-- url     : https://prove2.me/theorems/96f48f0b-463d-5d84-8231-dfa6909ea5b3
-- title:
--   Arithmetic Model Flag Height Fourth Statement
-- statement:
--   Definitions and structural lemmas for Arithmetic Model Flag Height Fourth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticModelFlagHeightFourthStatement.lean

import Mathlib
import Definitions.hex_28.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightFourth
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


