-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.sval_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:18:46.200719+00:00
-- url     : https://prove2.me/submissions/d4f311e6-440a-40e4-8b04-d93b39bb26f7

import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.H1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  TensorProduct
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
private lemma gs_eq_stalkMap_germ {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Y) (U : X.Opens) (hy : f y ∈ U) (a : Γ(X, U)) :
    gs f y U a = (f.stalkMap y).hom (X.presheaf.germ U (f y) hy a) := by
  rw [gs, dif_pos hy]
  first
    | exact (Scheme.Hom.germ_stalkMap_apply f U y hy a).symm
    | (erw [Scheme.Hom.germ_stalkMap_apply])
    | (erw [Scheme.Hom.germ_stalkMap_apply]; rfl)
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
end ReciprocityTheory.ChartRestriction.G.H1
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  TensorProduct
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution {X Y Y' Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ₁ : K → (Y' ⟶ X)}
    {ε₁ : K → ℤ} {s₁ : LB.Sec (LB.LinComb L φ₁ ε₁)} {φ₂ : K' → (Y ⟶ X)} {ε₂ : K' → ℤ} {s₂ : LB.Sec (LB.LinComb L φ₂ ε₂)}
    {h : Y' ⟶ Y} (H : GeneratorPullback.SecScal L φ₁ ε₁ s₁ φ₂ ε₂ s₂ h 1) (r : Z ⟶ Y') (z : Z) {J} (hJ : Good L z J) :
    sval s₁ r z J = sval s₂ (r ≫ h) z J := by
  have hψ : ∀ k, (Sum.elim (fun k => J (r ≫ φ₁ k)) (fun k => J ((r ≫ h) ≫ φ₂ k)) : K ⊕ K' → L.ι) k =
      J (r ≫ (Sum.elim φ₁ (fun k => h ≫ φ₂ k)) k) := by
    intro k
    cases k <;> simp [Category.assoc]
  have hcoh : LB.Coh L (Sum.elim φ₁ (fun k => h ≫ φ₂ k))
      (Sum.elim (fun k => J (r ≫ φ₁ k)) (fun k => J ((r ≫ h) ≫ φ₂ k))) := by
    intro k₁ k₂ he
    rw [hψ, hψ, he]
  have key := H (fun k => J (r ≫ φ₁ k)) (fun k => J ((r ≫ h) ≫ φ₂ k)) hcoh
  simp only [resTop, map_one, one_mul] at key
  have hz1 : r z ∈ LB.wchart L φ₁ (fun k => J (r ≫ φ₁ k)) := by
    show r z ∈ (⋂ k, _ : Set _)
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro k
    exact hJ (r ≫ φ₁ k)
  have hz2 : r z ∈ LB.wchart L (fun k => h ≫ φ₂ k) (fun k => J ((r ≫ h) ≫ φ₂ k)) := by
    show r z ∈ (⋂ k, _ : Set _)
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro k
    exact hJ ((r ≫ h) ≫ φ₂ k)
  have hz3 : (r ≫ h) z ∈ LB.wchart L φ₂ (fun k => J ((r ≫ h) ≫ φ₂ k)) := by
    show (r ≫ h) z ∈ (⋂ k, _ : Set _)
    simp only [Set.mem_iInter, Set.mem_preimage]
    intro k
    exact hJ ((r ≫ h) ≫ φ₂ k)
  unfold sval
  have hz3' : h (r z) ∈ LB.wchart L φ₂ (fun k => J ((r ≫ h) ≫ φ₂ k)) := hz3
  have hg : Y'.presheaf.germ _ (r z) hz1 (s₁.f (fun k => J (r ≫ φ₁ k))) =
      (h.stalkMap (r z)).hom (Y.presheaf.germ _ (h (r z)) hz3' (s₂.f (fun k => J ((r ≫ h) ≫ φ₂ k)))) := by
    erw [Scheme.Hom.germ_stalkMap_apply]
    have e1 := TopCat.Presheaf.germ_res_apply Y'.presheaf
      (homOfLE (inf_le_left : LB.wchart L φ₁ (fun k => J (r ≫ φ₁ k)) ⊓
        LB.wchart L (fun k => h ≫ φ₂ k) (fun k => J ((r ≫ h) ≫ φ₂ k)) ≤ LB.wchart L φ₁ (fun k => J (r ≫ φ₁ k))))
      (r z) ⟨hz1, hz2⟩ (s₁.f (fun k => J (r ≫ φ₁ k)))
    have e2 := TopCat.Presheaf.germ_res_apply Y'.presheaf
      (homOfLE (inf_le_right.trans (fun _ hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k) :
        LB.wchart L φ₁ (fun k => J (r ≫ φ₁ k)) ⊓
          LB.wchart L (fun k => h ≫ φ₂ k) (fun k => J ((r ≫ h) ≫ φ₂ k)) ≤
            h ⁻¹ᵁ LB.wchart L φ₂ (fun k => J ((r ≫ h) ≫ φ₂ k))))
      (r z) ⟨hz1, hz2⟩ ((h.app (LB.wchart L φ₂ (fun k => J ((r ≫ h) ≫ φ₂ k)))).hom
        (s₂.f (fun k => J ((r ≫ h) ≫ φ₂ k))))
    rw [← e1]
    erw [← e2]
    first
      | exact (congrArg (fun t => Y'.presheaf.germ _ (r z) ⟨hz1, hz2⟩ t) key).symm
      | (rw [key]; done)
      | (erw [key]; done)
      | (simp only [key]; done)
      | (rw [key]; erw [map_one, one_mul])
      | (rw [key]; simp)
      | (rw [key]; rw [RingHom.map_one, one_mul])
  erw [gs_eq_stalkMap_germ r z _ hz1, gs_eq_stalkMap_germ (r ≫ h) z _ hz3, hg]
  first
    | rw [Scheme.Hom.stalkMap_comp]
    | erw [Scheme.Hom.stalkMap_comp]
  first
    | rfl
    | erw [CommRingCat.comp_apply]
    | simp only [CommRingCat.hom_comp, RingHom.comp_apply]
end ReciprocityTheory.ChartRestriction.G.H1
