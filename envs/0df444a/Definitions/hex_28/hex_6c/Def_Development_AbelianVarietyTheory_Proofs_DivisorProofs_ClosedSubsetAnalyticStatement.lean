-- Prove2me | Definitions.hex_28.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetAnalyticStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetAnalyticStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:19.51874+00:00
-- url     : https://prove2.me/theorems/286cf4ee-380f-5480-bb3b-8c808d782702
-- title:
--   Closed Subset Analytic Statement
-- statement:
--   Definitions and structural lemmas for Closed Subset Analytic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedSubsetAnalyticStatement.lean

import Mathlib
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetAnalytic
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


