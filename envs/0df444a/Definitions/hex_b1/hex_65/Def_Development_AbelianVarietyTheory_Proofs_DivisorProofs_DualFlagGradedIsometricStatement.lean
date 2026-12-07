-- Prove2me | Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFlagGradedIsometricStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFlagGradedIsometricStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T19:25:16.347785+00:00
-- url     : https://prove2.me/theorems/b165ad69-bb47-50c9-919d-11c33d404fa4
-- title:
--   Dual Flag Graded Isometric Statement
-- statement:
--   Definitions and structural lemmas for Dual Flag Graded Isometric Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualFlagGradedIsometricStatement.lean

import Mathlib
import Definitions.hex_49.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFlagGradedIsometric
import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_5f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnSeqShortExact
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas relCot dRel IsRelAcyclic)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder


