-- Prove2me | Definitions.hex_dd.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineLaplace
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineLaplace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:36.918339+00:00
-- url     : https://prove2.me/theorems/dd6586d9-f07a-5706-a9f0-dd983ef031b6
-- title:
--   Proj Line Laplace
-- statement:
--   Definitions and structural lemmas for Proj Line Laplace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean

import Mathlib
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLaplacianLogGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology InnerProductSpace Laplacian MeasureTheory
namespace LineChart
def chartPot (A : HermLine (PBlk 2)) (L : (Fin (1 + 1) → ℂ) ≃ₗ[ℂ] (((k : Unit) → PBlk 2 k) → ℂ)) (w : ℂ) : ℝ :=
  Real.log (A.h (lineLift (L (Fin.cons 1 fun _ => w))))
def chartPotInf (A : HermLine (PBlk 2)) (L : (Fin (1 + 1) → ℂ) ≃ₗ[ℂ] (((k : Unit) → PBlk 2 k) → ℂ))
    (t : ℂ) : ℝ :=
  Real.log (A.h (lineLift (L (Fin.cons t fun _ => 1))))
end LineChart
end GroundTheory.Heights₂.Heights.LowerBoundFree


