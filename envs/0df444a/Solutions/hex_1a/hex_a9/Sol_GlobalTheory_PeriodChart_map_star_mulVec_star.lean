-- Prove2me | solution 1 for GlobalTheory.PeriodChart.map_star_mulVec_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:27:00.019726+00:00
-- url     : https://prove2.me/submissions/5622a2e2-7858-4e56-a837-b44d84beb707

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_3c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataLinearChart
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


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
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat transl IsFactor IsMetric)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Real CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.PeriodChart
namespace GlobalTheory.PeriodChart
theorem _root_.solution {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    M.map star *ᵥ star w = star (M *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.vecMul_transpose]
  rfl
end GlobalTheory.PeriodChart
