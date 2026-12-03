-- Prove2me | solution 1 for GlobalTheory.AbPartSym.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:56:39.880009+00:00
-- url     : https://prove2.me/submissions/ef1c688f-d650-4f54-b9b3-e24235fd8d42

import Mathlib
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_3e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartIsoCarriesSymmetryValues
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ac.hex_88.Thm_GlobalTheory_SymLiftOdd_isGen_of_gm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.Ex.AbPartIso
noncomputable section
open GlobalTheory GlobalTheory.AbPartSym
namespace GlobalTheory.AbPartSym
theorem _root_.solution {X₁ X₂ B Y Y' : Scheme.{0}} {L₁ : LB X₁} {L₂ : LB X₂} {f₁ : B ⟶ X₁} {f₂ : B ⟶ X₂}
    (w : LB.Iso (L₁.pull f₁) (L₂.pull f₂)) (hw : w.IsGen) (h₁ : L₁.IsLB) (h₂ : L₂.IsLB) {K : Type} [Fintype K]
    (φ' : K → (Y' ⟶ B)) {φ : K → (Y ⟶ X₁)} {ε : K → ℤ} (h : Y' ⟶ Y) (hc : ∀ k, φ' k ≫ f₁ = h ≫ φ k)
    (t : LB.Gen (LB.LinComb L₁ φ ε)) (ht : t.IsGen) :
    ∃ u : LB.Gen (LB.LinComb L₂ (fun k => φ' k ≫ f₂) ε), u.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) J₂ J₁,
      Good L₂ z J₂ → Good L₁ z J₁ → val u r z J₂ =
        (∏ k, gw w (r ≫ φ' k) z (J₂ ((r ≫ φ' k) ≫ f₂)) (fun _ => J₁ ((r ≫ φ' k) ≫ f₁)) ^ ε k) * val t (r ≫ h) z J₁ := by
  let c := chartPullLinComb L₁ f₁ φ' φ ε h hc
  let a : LB.Gen (LB.LinComb (L₁.pull f₁) φ' ε) := ⟨fun j => res (c.le j) (pullU h _ (t.s (c.idx j)))⟩
  have va : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) j, r z ∈ LB.wchart (L₁.pull f₁) φ' j →
      gm r z (LB.wchart (L₁.pull f₁) φ' j) (a.s j) =
        gm (r ≫ h) z (LB.wchart L₁ φ fun k => j k PUnit.unit) (t.s fun k => j k PUnit.unit) := fun Z r z j hj =>
    (gm_res r z (c.le j) hj _).trans (gm_pull r h z _ (c.le j hj) _)
  have ha : a.IsGen := ReciprocityTheory.ChartRestriction.G.Geo.Tor.isGen_of_gm a fun y j j' hj hj' => by
    rw [va _ _ y j hj, va _ _ y j' hj', Category.id_comp]
    refine (gen_trans ht h y (c.le j hj) (c.le j' hj')).trans (congrArg (· * _) ?_)
    exact ((gm_linComb L₁ φ ε h y _ _ (c.le j hj) (c.le j' hj')).symm.trans (c.g y j j' hj hj').symm).trans
      (gm_linComb (L₁.pull f₁) φ' ε (𝟙 Y') y j j' hj hj')
  obtain ⟨u, hu, hv⟩ := exists_up ((isGen_iff w).1 hw) h₂ (pull_isLB h₁ f₁) a ha
  refine ⟨u, hu, fun Z r z J₂ J₁ g₂ g₁ => ?_⟩
  have m : r z ∈ LB.wchart (L₁.pull f₁) φ' fun k _ => J₁ ((r ≫ φ' k) ≫ f₁) :=
    Set.mem_iInter.2 fun k => mem_pull.2 (g₁ ((r ≫ φ' k) ≫ f₁))
  refine (hv Z r z _ _ (g₂.mem _ r) m).trans (congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) ?_)
  · rw [Category.assoc]
  · exact (va Z r z _ m).trans (val_of t (r ≫ h) z J₁ _ fun k => by
      rw [Category.assoc, Category.assoc, hc]).symm
end GlobalTheory.AbPartSym
