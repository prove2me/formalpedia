-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.weilUnit_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:24:22.145207+00:00
-- url     : https://prove2.me/submissions/69788bcb-cdda-4fd0-b6a0-1640226a3694

import Mathlib
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Definitions.hex_24.hex_ad.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CubNMulOfPow
import Theorems.hex_1a.hex_4f.Thm_PositivityTheory_Xgn_TestGroupPoint_wq_level
import Theorems.hex_df.hex_41.Thm_PositivityTheory_HtPt_Weilfun_exists_good_at
import Theorems.hex_23.hex_2a.Thm_PositivityTheory_HtPt_Weilfun_gm_id_weilUnit
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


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
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (c : CubicalStr G L) (N M n : ℕ) (hn : n = N * M) {T : Over S} {x y x' y' : T ⟶ G}
    (hx : x ^ N = 1) (hy : y ^ N = 1) (hx' : x' ^ n = 1) (hy' : y' ^ n = 1) (e₁ : x = x') (e₂ : y = y' ^ M) :
    weilUnit c N T x y hx hy = weilUnit c n T x' y' hx' hy' := by
  subst hn e₁ e₂
  apply Units.ext
  apply fn_ext
  intro z _
  obtain ⟨J, hJ⟩ := exists_good_at L z
  have h1 := gm_id_weilUnit c N hx hy z hJ
  have h2 := gm_id_weilUnit c (N * M) hx' hy' z hJ
  rw [wq_level (isCub_cubV c hJ) N M hx] at h2
  have h3 := congrArg Units.val (h1.trans h2.symm)
  simp only [gm_val (𝟙 T.left) z ⊤ trivial] at h3
  simp only [gs, dif_pos (show (𝟙 T.left : T.left ⟶ T.left) z ∈ (⊤ : T.left.Opens) from trivial)]
  exact h3
end PositivityTheory.Xgn.TestGroupPoint
