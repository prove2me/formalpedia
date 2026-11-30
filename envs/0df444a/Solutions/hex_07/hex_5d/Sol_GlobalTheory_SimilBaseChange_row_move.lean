-- Prove2me | solution 1 for GlobalTheory.SimilBaseChange.row_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:16:53.964941+00:00
-- url     : https://prove2.me/submissions/50ca900e-a388-4f7a-ad5c-860144749b33

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOrigin
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimilitudeIsoThetaProductBaseChange
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CmpValBaseChangeSimilitude
import Theorems.hex_16.hex_0f.Thm_GlobalTheory_SimilBaseChange_good_comp
import Theorems.hex_87.hex_e5.Thm_GlobalTheory_SimilBaseChange_val_comp
import Theorems.hex_8b.hex_29.Thm_GlobalTheory_SimilBaseChange_val_move
import Theorems.hex_df.hex_5d.Thm_GlobalTheory_KeyBasis_via_val
import Theorems.hex_b5.hex_43.Thm_GlobalTheory_KeyRow_cancel_units
import Theorems.hex_a8.hex_bd.Thm_GlobalTheory_KeyVia_appLE_cst
import Theorems.hex_df.hex_04.Thm_GlobalTheory_RelBasis_gs_comp
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilBaseChange
variable {R : Type} [CommRing R]
namespace GlobalTheory.SimilBaseChange
theorem _root_.solution {R' : Type} [CommRing R'] {x : KeyIn R} {x' : KeyIn R'} {f : R →+* R'} {φ u} {m N : ℕ}
    {al : Matrix (Fin 4) (Fin 4) ℤ} {b : Fin N → RR x m} {b' : Fin N → RR x' m} {ξ : Fin 4 → Pt x} {ξ' : Fin 4 → Pt x'}
    {w : LB.Gen (LB.LinComb x.P.L (K := Fin 4 ⊕ Fin 4) (Sum.elim (fun r => (alMap x al r (ξ r)).left)
      (fun c => (Out.powPr x.P.A c).left)) (Sum.elim (fun _ => 1) (fun _ => -(m : ℤ))))}
    {w' : LB.Gen (LB.LinComb x'.P.L (K := Fin 4 ⊕ Fin 4) (Sum.elim (fun r => (alMap x' al r (ξ' r)).left)
      (fun c => (Out.powPr x'.P.A c).left)) (Sum.elim (fun _ => 1) (fun _ => -(m : ℤ))))}
    (q : (Fin 4 → Fin N) → R) (hth : KeyVia.Via u 1 x'.th.f x.th.f) (hb : ∀ k, SecVia x' x φ u (b' k) (b k))
    {ψ : (Out.powObj x'.P.A 4).left ⟶ (Out.powObj x.P.A 4).left}
    (hψ : ψ ≫ (Out.powObj x.P.A 4).hom = (Out.powObj x'.P.A 4).hom ≫ spMap f)
    (hc : ∀ c : Fin 4, (Out.powPr x'.P.A c).left ≫ φ = ψ ≫ (Out.powPr x.P.A c).left)
    (ha : ∀ r, (alMap x' al r (ξ' r)).left ≫ φ = ψ ≫ (alMap x al r (ξ r)).left)
    (P : PMaps u _ _ _ w' w ψ)
    (H : ∀ (y : (Out.powObj x.P.A 4).left) J, Good x.P.L y J →
      ∏ r, gs (alMap x al r (ξ r)).left y _ (x.th.f (J (alMap x al r (ξ r)).left)) =
        (val w (𝟙 _) y J).val * ∑ I' : Fin 4 → Fin N, gs (𝟙 _) y ⊤ (cst (Out.powObj x.P.A 4).hom ⊤ (q I')) *
          ∏ c, gs (Out.powPr x.P.A c).left y (x.P.L.U (J (Out.powPr x.P.A c).left))
            ((b (I' c)).f (J (Out.powPr x.P.A c).left)))
    (z : (Out.powObj x'.P.A 4).left) (J') (hJ' : Good x'.P.L z J') :
    ∏ r, gs (alMap x' al r (ξ' r)).left z _ (x'.th.f (J' (alMap x' al r (ξ' r)).left)) =
      (val w' (𝟙 _) z J').val * ∑ I' : Fin 4 → Fin N, gs (𝟙 _) z ⊤ (cst (Out.powObj x'.P.A 4).hom ⊤ (f (q I'))) *
        ∏ c, gs (Out.powPr x'.P.A c).left z (x'.P.L.U (J' (Out.powPr x'.P.A c).left))
          ((b' (I' c)).f (J' (Out.powPr x'.P.A c).left)) := by
  choose J hJ using fun χ : (Out.powObj x'.P.A 4).left ⟶ x.P.A.left => exists_chart x.P.isLB (χ z)
  have E := congrArg (ψ.stalkMap z).hom (H (ψ z) _ (good_comp hJ ψ))
  rw [map_prod, map_mul, map_sum] at E
  have hv := (val_comp w (𝟙 _) ψ hJ).trans ((congrArg (fun r => val w r z J)
    ((Category.comp_id ψ).trans (Category.id_comp ψ).symm)).trans
    (val_move (by rintro (r | c); exacts [ha r, hc c]) P (𝟙 _) z hJ hJ'))
  rw [Fintype.prod_sum_type] at hv
  simp only [Category.id_comp, Sum.elim_inl, Sum.elim_inr] at hv
  have hq : ∀ a : R, (ψ.stalkMap z).hom (gs (𝟙 _) (ψ z) ⊤ (cst (Out.powObj x.P.A 4).hom ⊤ a)) =
      gs (𝟙 _) z ⊤ (cst (Out.powObj x'.P.A 4).hom ⊤ (f a)) := fun a =>
    (RelBasis.gs_comp ψ (𝟙 _) z ⊤ trivial _).symm.trans ((congrArg (fun r => gs r z ⊤ _)
      ((Category.comp_id ψ).trans (Category.id_comp ψ).symm)).trans
      ((gs_appLE ψ ⊤ ⊤ le_top (𝟙 _) z trivial _).symm.trans
      (congrArg (gs (𝟙 _) z ⊤) (KeyVia.appLE_cst f _ _ hψ le_top a))))
  refine KeyRow.cancel_units (m := m)
    (fun r => gw u (alMap x' al r (ξ' r)).left z (J ((alMap x' al r (ξ' r)).left ≫ φ))
      (J' (alMap x' al r (ξ' r)).left))
    (fun c => gw u (Out.powPr x'.P.A c).left z (J ((Out.powPr x'.P.A c).left ≫ φ))
      (J' (Out.powPr x'.P.A c).left)) _ _ _
    (fun c k => gs (Out.powPr x'.P.A c).left z (x'.P.L.U (J' (Out.powPr x'.P.A c).left))
      ((b' k).f (J' (Out.powPr x'.P.A c).left))) ?_
  refine Eq.trans (Finset.prod_congr rfl fun r _ => ?_) (E.trans (congrArg₂ (· * ·) (congrArg Units.val hv)
    (Finset.sum_congr rfl fun I _ => ((map_mul _ _ _).trans (congrArg₂ (· * ·) (hq _) ((map_prod _ _ _).trans
      (Finset.prod_congr rfl fun c _ => ?_)))))))
  · refine Eq.trans ?_ (RelBasis.gs_comp ψ _ z _ (hJ (ψ ≫ _)) _)
    rw [← ha]
    exact (KeyBasis.via_val hth _ z (hJ _) (hJ' _)).symm
  · refine Eq.trans (RelBasis.gs_comp ψ _ z _ (hJ (ψ ≫ _)) _).symm ?_
    rw [← hc]
    exact KeyBasis.via_val (w := u) (hb (I c)) _ z (hJ _) (hJ' _)
end GlobalTheory.SimilBaseChange
