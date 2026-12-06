-- Prove2me | solution 1 for GlobalTheory.FormalPic.FLB.ofPull_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:39.041073+00:00
-- url     : https://prove2.me/submissions/dffc6b0f-5e07-497f-833e-d115f59b84ea

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
open GlobalTheory.FormalPic.FLB
variable {Y Y' : Scheme.{0}} (q : ∀ e, X e ⟶ Y) (hq : ∀ e, i e ≫ q (e + 1) = q e)
namespace GlobalTheory.FormalPic.FLB
theorem _root_.solution (f : Y ⟶ Y') {A : LB Y'} (hA : A.IsLB) :
    (ofPull q hq (A.pull f) (pull_isLB hA f)).Iso
      (ofPull (fun e => q e ≫ f) (fun e => by rw [← Category.assoc, hq]) A hA) :=
  iso_of_chartPull (fun e => q e ≫ f) (fun J => J ⟨⟩ ⟨⟩) (fun J => J ⟨⟩) (fun e J x hx => (mem_pull (F := f) (x := q e x) (J := J ⟨⟩)).1 (mem_pull.1 hx))
    (fun _ _ _ hx => mem_pull.1 hx)
    (fun e x k l hk hl => ((Geo.Tor.chartPullPull (A.pull f) (q e) (q e) rfl).g x k l hk hl).trans
      (gm_pull_g A f (q e) x _ _ (mem_pull.1 hk) (mem_pull.1 hl)))
    (fun e x k l hk hl => (Geo.Tor.chartPullPull A (q e ≫ f) (q e ≫ f) rfl).g x k l hk hl)
    (fun e => by rw [← Category.assoc, hq]) (PolBaseChange.lbIso_refl hA)
end GlobalTheory.FormalPic.FLB
