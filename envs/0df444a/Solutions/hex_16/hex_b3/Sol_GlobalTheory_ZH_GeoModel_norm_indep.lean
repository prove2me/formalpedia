-- Prove2me | solution 1 for GlobalTheory.ZH.GeoModel.norm_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:53:41.582498+00:00
-- url     : https://prove2.me/submissions/de5859b6-996e-4092-8d1e-b30724e9d1b8

import Mathlib
import Definitions.hex_6a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsBasisB
import Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsLevelPoint
import Theorems.hex_43.hex_14.Thm_GlobalTheory_ZH_GeoModel_norm_unit
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GeoModel
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.UT
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p}
namespace GlobalTheory.ZH.GeoModel
theorem _root_.solution {X : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (ψ : K → (Sp (OO p) ⟶ X)) (ε : K → ℤ)
    (t : LB.Gen (LB.LinComb L (fun k => gPt p ≫ ψ k) ε)) (ht : t.IsGen) (j j' : K → L.ι)
    (hj : ∀ k, ⊤ ≤ ψ k ⁻¹ᵁ L.U (j k)) (hj' : ∀ k, ⊤ ≤ ψ k ⁻¹ᵁ L.U (j' k)) :
    ‖valF (𝟙 (Sp (PadicAlgCl p))) _ (t.s j).val‖ = ‖valF (𝟙 (Sp (PadicAlgCl p))) _ (t.s j').val‖ ∧
      valF (𝟙 (Sp (PadicAlgCl p))) _ (t.s j).val ≠ 0 := by
  have a : ⊤ ≤ (𝟙 (Sp (PadicAlgCl p))) ⁻¹ᵁ LB.wchart L (fun k => gPt p ≫ ψ k) j :=
    fun w _ => Set.mem_iInter.2 fun k => hj k (x := gPt p w) trivial
  have a' : ⊤ ≤ (𝟙 (Sp (PadicAlgCl p))) ⁻¹ᵁ LB.wchart L (fun k => gPt p ≫ ψ k) j' :=
    fun w _ => Set.mem_iInter.2 fun k => hj' k (x := gPt p w) trivial
  have b : ⊤ ≤ (𝟙 (Sp (PadicAlgCl p))) ⁻¹ᵁ
      (LB.wchart L (fun k => gPt p ≫ ψ k) j ⊓ LB.wchart L (fun k => gPt p ≫ ψ k) j') :=
    fun w _ => ⟨a (x := w) trivial, a' (x := w) trivial⟩
  refine ⟨?_, ?_⟩
  · let E := Units.map (GlobalTheory.Points.valMap (𝟙 (Sp (PadicAlgCl p))) _ b).hom.toMonoidHom
    let Nn : (PadicAlgCl p)ˣ →* ℝˣ := Units.map (normHom (α := PadicAlgCl p)).toMonoidHom
    have e := congrArg (fun x => Nn (E x)) (ht j j')
    have hg : Nn (E ((LB.LinComb L (fun k => gPt p ≫ ψ k) ε).g j j')) = 1 := by
      show Nn (E (∏ k, _)) = 1
      rw [map_prod, map_prod]
      refine Finset.prod_eq_one fun k _ => ?_
      rw [map_zpow, map_zpow]
      have : Nn (E (res (le_inf (inf_le_left.trans (LB.wchart_le L (fun k => gPt p ≫ ψ k) j k))
          (inf_le_right.trans (LB.wchart_le L (fun k => gPt p ≫ ψ k) j' k)) :
          LB.wchart L (fun k => gPt p ≫ ψ k) j ⊓ LB.wchart L (fun k => gPt p ≫ ψ k) j' ≤
            (gPt p ≫ ψ k) ⁻¹ᵁ (L.U (j k) ⊓ L.U (j' k)))
          (pullU (gPt p ≫ ψ k) _ (L.g (j k) (j' k))))) = 1 := by
        apply Units.ext
        have h1 := norm_unit (ψ k) (L.U (j k) ⊓ L.U (j' k))
          (fun w _ => ⟨hj k (x := w) trivial, hj' k (x := w) trivial⟩) (L.g (j k) (j' k))
        rw [← Category.id_comp (gPt p ≫ ψ k), GlobalTheory.Points.valR_comp] at h1
        exact (congrArg norm ((GlobalTheory.Points.valR_eq _ _ b _).symm.trans
          (GlobalTheory.Points.valR_res (U := (gPt p ≫ ψ k) ⁻¹ᵁ (L.U (j k) ⊓ L.U (j' k))) _
          (le_inf (inf_le_left.trans (LB.wchart_le L (fun k => gPt p ≫ ψ k) j k))
          (inf_le_right.trans (LB.wchart_le L (fun k => gPt p ≫ ψ k) j' k))) b _))).trans h1
      exact (congrArg (· ^ ε k) this).trans (one_zpow _)
    have e2 : Nn (E (res inf_le_left (t.s j))) = Nn (E (res inf_le_right (t.s j'))) := by
      refine e.trans ?_
      refine (congrArg Nn (map_mul E _ _)).trans ((map_mul Nn _ _).trans ?_)
      exact (congrArg (· * _) hg).trans (one_mul _)
    have e3 := congrArg Units.val e2
    refine (congrArg norm ((GlobalTheory.Points.valR_eq _ _ b _).symm.trans
      (GlobalTheory.Points.valR_res _ inf_le_left b (t.s j).val))).symm.trans (Eq.trans e3 ?_)
    exact congrArg norm ((GlobalTheory.Points.valR_eq _ _ b _).symm.trans
      (GlobalTheory.Points.valR_res _ inf_le_right b (t.s j').val))
  · exact (GlobalTheory.Points.valR_eq _ _ a (t.s j).val).trans_ne ((t.s j).isUnit.map _).ne_zero
end GlobalTheory.ZH.GeoModel
