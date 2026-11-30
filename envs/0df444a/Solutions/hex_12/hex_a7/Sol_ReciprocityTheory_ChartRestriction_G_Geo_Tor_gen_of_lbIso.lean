-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gen_of_lbIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:49:49.536414+00:00
-- url     : https://prove2.me/submissions/6c4485c8-ebf4-42fe-8a64-984a8f9c25c1

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {X Y : Scheme.{0}} {M : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
    {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ} (h : LBIso (LB.LinComb M φ ε) (LB.LinComb M φ' ε')) :
    ∃ t : LB.Gen (LB.LinComb M (Sum.elim φ' φ) (Sum.elim ε' fun k => -ε k)), t.IsGen := by
  obtain ⟨w, hw⟩ := h
  have le : ∀ j : K' ⊕ K → M.ι, LB.wchart M (Sum.elim φ' φ) j ≤
      LB.wchart M φ' (j ∘ Sum.inl) ⊓ LB.wchart M φ (j ∘ Sum.inr) := fun j y hy =>
    ⟨Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy (Sum.inl k), Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy (Sum.inr k)⟩
  refine ⟨⟨fun j => res (le j) (w.s (j ∘ Sum.inl, j ∘ Sum.inr))⟩, isGen_of_gm _ fun y j j' hj hj' => ?_⟩
  have hm : (𝟙 Y : Y ⟶ Y) y ∈ (LB.wchart M φ' (j ∘ Sum.inl) ⊓ LB.wchart M φ (j ∘ Sum.inr)) ⊓
      (LB.wchart M φ' (j' ∘ Sum.inl) ⊓ LB.wchart M φ (j' ∘ Sum.inr)) := ⟨le j hj, le j' hj'⟩
  have e₀ := congrArg (gm (𝟙 Y) y _) (hw (j ∘ Sum.inl, j ∘ Sum.inr) (j' ∘ Sum.inl, j' ∘ Sum.inr))
  have e₁ := (gm_div (LB.LinComb M φ ε) (LB.LinComb M φ' ε') (𝟙 Y) y (j ∘ Sum.inl, j ∘ Sum.inr) (j' ∘ Sum.inl, j' ∘ Sum.inr)
    hm).trans (congrArg₂ (fun a b => a * b⁻¹) (gm_linComb M φ' ε' (𝟙 Y) y _ _ hm.1.1 hm.2.1)
      (gm_linComb M φ ε (𝟙 Y) y _ _ hm.1.2 hm.2.2))
  refine (gm_res (𝟙 Y) y (le j) hj _).trans (((gm_res (𝟙 Y) y inf_le_left hm _).symm.trans (e₀.trans ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) e₁ (gm_res (𝟙 Y) y inf_le_right hm _))))).trans
    (congrArg₂ (· * ·) ?_ (gm_res (𝟙 Y) y (le j') hj' _).symm))
  rw [trF, Fintype.prod_sum_type]
  exact congrArg₂ (· * ·) rfl (prod_neg _ ε rfl).symm
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
