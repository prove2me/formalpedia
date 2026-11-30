-- Prove2me | solution 1 for GlobalTheory.GoodPoint.exists_gen_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:53:32.975581+00:00
-- url     : https://prove2.me/submissions/c0681f13-5d69-428b-9b64-093ae6ae97d5

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
import Theorems.hex_6c.hex_c7.Thm_GlobalTheory_FunDescent_app_injective
import Theorems.hex_c7.hex_67.Thm_GlobalTheory_FunDescent_isUnit_of_isUnit_app
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {X Y W S₀ : Scheme.{0}} {L : LB W} {K : Type} [Fintype K]
namespace GlobalTheory.GoodPoint
theorem _root_.solution (hL : L.IsLB) (π : X ⟶ Y) [Flat π] [Surjective π] {I : Type} (τ : I → (X ⟶ X))
    (hτ : ∀ i, τ i ≫ π = π)
    (hd : ∀ (U : Y.Opens) (f : Γ(X, π ⁻¹ᵁ U)),
      (∀ i (e : π ⁻¹ᵁ U ≤ τ i ⁻¹ᵁ (π ⁻¹ᵁ U)), ((τ i).appLE _ _ e).hom f = f) → ∃ g, (π.app U).hom g = f)
    (ψ : K → (Y ⟶ W)) (ε : K → ℤ) (u : LB.Gen (LB.LinComb L (fun k => π ≫ ψ k) ε)) (hu : u.IsGen)
    (hinv : ∀ i y J, Good L y J → val u (τ i) y J = val u (𝟙 X) y J) :
    ∃ t : LB.Gen (LB.LinComb L ψ ε), t.IsGen := by
  have le : ∀ j : K → L.ι, π ⁻¹ᵁ LB.wchart L ψ j ≤ LB.wchart L (fun k => π ≫ ψ k) j := fun j y hy =>
    Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k
  have ex : ∀ j : K → L.ι, ∃ g, (π.app (LB.wchart L ψ j)).hom g = (res (le j) (u.s j)).val := fun j => by
    refine hd _ _ fun i e => fn_ext fun y hy => ?_
    choose J hJ using fun χ : X ⟶ W => exists_chart hL (χ y)
    have e₁ : ∀ k, τ i ≫ π ≫ ψ k = 𝟙 X ≫ π ≫ ψ k := fun k => by
      rw [← Category.assoc, hτ, Category.id_comp]
    have h := hinv i y J hJ
    rw [val_of u (τ i) y J (fun k => J (𝟙 X ≫ π ≫ ψ k)) (fun k => by rw [e₁])] at h
    have m₀ := Good.mem hJ (fun k => π ≫ ψ k) (𝟙 X)
    have m₁ : τ i y ∈ LB.wchart L (fun k => π ≫ ψ k) (fun k => J (𝟙 X ≫ π ≫ ψ k)) := by
      have := Good.mem hJ (fun k => π ≫ ψ k) (τ i)
      simp only [e₁] at this
      exact this
    refine (gs_appLE (τ i) _ _ e (𝟙 X) y hy _).trans ?_
    have hy' : τ i y ∈ π ⁻¹ᵁ LB.wchart L ψ j := e hy
    rw [Category.id_comp]
    refine ((gs_unit (τ i) y _ hy' _).trans (congrArg Units.val ?_)).trans (gs_unit (𝟙 X) y _ hy _).symm
    refine ((gm_res (τ i) y (le j) hy' _).trans ?_).trans (gm_res (𝟙 X) y (le j) hy _).symm
    refine ((gen_trans hu (τ i) y (le j hy') m₁).trans ?_).trans (gen_trans hu (𝟙 X) y (le j hy) m₀).symm
    exact congrArg₂ (· * ·) (by simp only [trF, e₁]) h
  choose g hg using ex
  have hun : ∀ j, IsUnit (g j) := fun j =>
    GlobalTheory.FunDescent.isUnit_of_isUnit_app π _ _ (by rw [hg]; exact Units.isUnit _)
  have v : ∀ j (y : X), π y ∈ LB.wchart L ψ j → gs (𝟙 X ≫ π) y _ (g j) =
      (gm (𝟙 X) y (LB.wchart L (fun k => π ≫ ψ k) j) (u.s j)).val := fun j y hy =>
    (gs_pull (𝟙 X) π y _ hy _).symm.trans ((congrArg (gs (𝟙 X) y _) (hg j)).trans
      ((gs_unit (𝟙 X) y _ hy _).trans (congrArg Units.val (gm_res (𝟙 X) y (le j) hy _))))
  refine ⟨⟨fun j => (hun j).unit⟩, fun j j' => Units.ext ?_⟩
  refine GlobalTheory.FunDescent.app_injective π (LB.wchart L ψ j ⊓ LB.wchart L ψ j') (fn_ext fun y hy => ?_)
  refine (gs_pull (𝟙 X) π y _ hy _).trans (Eq.trans ?_ (gs_pull (𝟙 X) π y _ hy _).symm)
  refine ((gs_res _ y _ hy _).trans (v j y hy.1)).trans (Eq.trans ?_ ((gs_mul _ y _ hy _ _).trans
    (congrArg₂ (· * ·) ((gs_unit _ y _ hy _).trans
      (congrArg Units.val (gm_linComb L ψ ε (𝟙 X ≫ π) y j j' hy.1 hy.2)))
      ((gs_res _ y _ hy _).trans (v j' y hy.2)))).symm)
  rw [gen_trans hu (𝟙 X) y (le j hy.1) (le j' hy.2), Units.val_mul]
  simp only [trF, Category.assoc]
end GlobalTheory.GoodPoint
