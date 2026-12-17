-- Prove2me | Definitions.hex_61.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUnipotentTriangularizingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUnipotentTriangularizingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:05:54.446834+00:00
-- url     : https://prove2.me/theorems/616866ee-eb1b-5099-a768-ec7e35eed5c2
-- title:
--   Exists Block Unipotent Triangularizing Statement
-- statement:
--   Definitions and structural lemmas for Exists Block Unipotent Triangularizing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockUnipotentTriangularizingStatement.lean

import Mathlib
import Definitions.hex_b2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUnipotentTriangularizing
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt


