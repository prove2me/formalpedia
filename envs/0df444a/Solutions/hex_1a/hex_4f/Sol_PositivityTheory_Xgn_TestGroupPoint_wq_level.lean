-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.wq_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:24:07.119151+00:00
-- url     : https://prove2.me/submissions/a9bb5e49-5271-4d22-ba1d-b7695eb8fb32

import Mathlib
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Definitions.hex_24.hex_ad.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CubNMulOfPow
import Theorems.hex_ff.hex_7f.Thm_PositivityTheory_Xgn_TestGroupPoint_cubN_mul
import Theorems.hex_5a.hex_f4.Thm_PositivityTheory_Xgn_TestGroupPoint_cubN_mul_of_pow
import Theorems.hex_10.hex_4d.Thm_PositivityTheory_Xgn_TestGroupPoint_cubN_pow
import Theorems.hex_3c.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cubN_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (h : IsCub θ) (N M : ℕ) {x : A} (hx : x ^ N = 1) (y : A) :
    wq θ (N * M) x y = wq θ N x (y ^ M) := by
  unfold wq
  rw [cubN_mul h N M y x, cubN_mul_of_pow h N M hx y, ← cubN_pow h N M hx y,
    mul_inv_rev, _root_.mul_assoc, mul_inv_cancel_left]
end PositivityTheory.Xgn.TestGroupPoint
