-- Prove2me | solution 1 for GlobalTheory.GermJets.exists_unit_fnVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:50:17.963487+00:00
-- url     : https://prove2.me/submissions/f516a2fb-30d2-4475-b1e9-9fd005284f8b

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_23.hex_09.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFie
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_ad.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenOfTop
import Theorems.hex_f4.hex_8f.Thm_GlobalTheory_GermExist_top_le_preimage_wchart
import Theorems.hex_49.hex_dc.Thm_GlobalTheory_JetSer_fnVal_eq_fnValHom
import Theorems.hex_bc.hex_b0.Thm_GlobalTheory_JetSer_valSer_germ_fnVal
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermJets
namespace GlobalTheory.GermJets
theorem _root_.solution {A : Type} [CommRing A] {X : Scheme.{0}} (L : LB X) (hL : L.IsLB) (j : L.ι)
    (p : Spec (CommRingCat.of A) ⟶ X) (hp : ⊤ ≤ p ⁻¹ᵁ L.U j) (q : ℕ)
    (τ : LB.Gen (LB.LinComb L (K := Fin 1) (fun _ => p ≫ 𝟙 X) (fun _ => (q : ℤ)))) :
    ∃ u : A, IsUnit u ∧ ∀ (σ : H0 L q) (a : A),
      (∀ (z : Spec (CommRingCat.of A)) (J), Good L z J → sval σ p z J =
        gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) * (val τ (𝟙 _) z J).val) →
      JetSer.fnVal p _ (σ.f (fun _ => j)) = a * u := by
  have h₁ : ⊤ ≤ (𝟙 (Spec (CommRingCat.of A))) ⁻¹ᵁ LB.wchart L (K := Fin 1) (fun _ => p ≫ 𝟙 X) (fun _ => j) :=
    GermExist.top_le_preimage_wchart L _ j _ (fun _ => by rw [Category.id_comp, Category.comp_id]; exact hp)
  have h₂ : ⊤ ≤ p ⁻¹ᵁ LB.wchart L (K := Fin 1) (fun _ => 𝟙 X) (fun _ => j) :=
    GermExist.top_le_preimage_wchart L _ j _ (fun _ => by rw [Category.comp_id]; exact hp)
  refine ⟨JetSer.fnVal (𝟙 _) _ (τ.s (fun _ => j)).val, ?_, fun σ a h => ?_⟩
  · exact (JetSer.fnVal_eq_fnValHom _ _ h₁ _).symm ▸ (Units.isUnit (τ.s (fun _ => j))).map (JetSer.fnValHom _ _ h₁)
  · apply (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.injective
    apply TopCat.Presheaf.section_ext (Spec (CommRingCat.of A)).sheaf ⊤
    intro z hz
    obtain ⟨J, hJ, e⟩ := exists_good L hL z (K := Unit) (fun _ => p ≫ 𝟙 X) (fun _ => j) (fun _ _ _ => rfl)
      (fun _ => by rw [Category.comp_id]; exact hp hz)
    have := h z J hJ
    rw [sval_of σ p z J (fun _ => j) (fun _ => e ()),
      val_of τ _ z J (fun _ => j) (fun _ => by rw [Category.id_comp]; exact e ()),
      gs_eq _ z ⊤ trivial] at this
    refine (JetSer.valSer_germ_fnVal p _ h₂ z _).trans (this.trans ?_)
    refine (congrArg₂ (· * ·) rfl ((gs_unit (𝟙 _) z _ (h₁ hz) _).symm.trans
      (JetSer.valSer_germ_fnVal (𝟙 _) _ h₁ z _).symm)).trans ?_
    show _ = ((Spec (CommRingCat.of A)).presheaf.germ ⊤ z trivial).hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (a * _))
    rw [map_mul, map_mul]
    rfl
end GlobalTheory.GermJets
