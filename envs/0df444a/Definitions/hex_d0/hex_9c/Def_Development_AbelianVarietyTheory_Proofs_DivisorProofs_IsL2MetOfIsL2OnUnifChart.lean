-- Prove2me | Definitions.hex_d0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsL2MetOfIsL2OnUnifChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsL2MetOfIsL2OnUnifChart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T19:23:30.118346+00:00
-- url     : https://prove2.me/theorems/d09c2754-2cb4-5fd1-b6e0-45fdebb3680d
-- title:
--   Is L2 Met Of Is L2 On Unif Chart
-- statement:
--   Definitions and structural lemmas for Is L2 Met Of Is L2 On Unif Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsL2MetOfIsL2OnUnifChart.lean

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.Points
open GlobalTheory.LB (toMod)
open GlobalTheory.Twist (resM app_resM)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt per)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Real
namespace GlobalTheory.TorsionForm
end GlobalTheory.TorsionForm


