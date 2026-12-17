-- Prove2me | Definitions.hex_0e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeArithVarietyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeArithVarietyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:51:19.808316+00:00
-- url     : https://prove2.me/theorems/0e7487a4-1f4f-55ae-b336-cd979c5dc3ae
-- title:
--   Abelian Scheme Arith Variety Statement
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Arith Variety Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeArithVarietyStatement.lean

import Mathlib
import Definitions.hex_98.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeArithVariety
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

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


