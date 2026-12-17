-- Prove2me | Definitions.hex_53.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelFiniteCoverNormalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelFiniteCoverNormalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:31:52.16944+00:00
-- url     : https://prove2.me/theorems/53f8ec9f-48af-5d36-8df9-f6dd98766906
-- title:
--   Toroidal Model Finite Cover Normal Statement
-- statement:
--   Definitions and structural lemmas for Toroidal Model Finite Cover Normal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelFiniteCoverNormalStatement.lean

import Mathlib
import Definitions.hex_91.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelFiniteCoverNormal
import Mathlib
import Definitions.hex_b2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrBasis
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocGrLat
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


