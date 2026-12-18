-- Prove2me | Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelHeightLowerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelHeightLowerStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:20:24.236726+00:00
-- url     : https://prove2.me/theorems/7b6594cf-57dc-5492-99f8-3d1ece900a6b
-- title:
--   Toroidal Model Height Lower Statement
-- statement:
--   Definitions and structural lemmas for Toroidal Model Height Lower Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelHeightLowerStatement.lean

import Mathlib
import Definitions.hex_e3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelHeightLower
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


