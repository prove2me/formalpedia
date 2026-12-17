-- Prove2me | Definitions.hex_3e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAssignmentMorphismStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAssignmentMorphismStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:06:23.900192+00:00
-- url     : https://prove2.me/theorems/3e917730-9cfd-5eea-a4d3-17b6b95bca91
-- title:
--   Frame Assignment Morphism Statement
-- statement:
--   Definitions and structural lemmas for Frame Assignment Morphism Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameAssignmentMorphismStatement.lean

import Mathlib
import Definitions.hex_34.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAssignmentMorphism
import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical


