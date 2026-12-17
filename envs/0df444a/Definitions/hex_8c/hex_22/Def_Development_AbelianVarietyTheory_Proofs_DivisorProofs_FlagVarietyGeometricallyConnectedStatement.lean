-- Prove2me | Definitions.hex_8c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGeometricallyConnectedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGeometricallyConnectedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:27.255719+00:00
-- url     : https://prove2.me/theorems/8c227e56-a12e-5c61-8b6a-da0c08ddaa3e
-- title:
--   Flag Variety Geometrically Connected Statement
-- statement:
--   Definitions and structural lemmas for Flag Variety Geometrically Connected Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietyGeometricallyConnectedStatement.lean

import Mathlib
import Definitions.hex_aa.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGeometricallyConnected
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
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


