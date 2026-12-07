-- Prove2me | Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalDoublingIsometryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalDoublingIsometryStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T19:28:39.095602+00:00
-- url     : https://prove2.me/theorems/02043e09-530f-5014-ae28-61328c55adb9
-- title:
--   Arithmetic Functional Doubling Isometry Statement
-- statement:
--   Definitions and structural lemmas for Arithmetic Functional Doubling Isometry Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFunctionalDoublingIsometryStatement.lean

import Mathlib
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalDoublingIsometry
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff


