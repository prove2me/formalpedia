-- Prove2me | solution 1 for GlobalTheory.SimilBaseChange.cmpVal_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:06.083968+00:00
-- url     : https://prove2.me/submissions/0a64a506-a174-43fb-be92-50ba48811234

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
import Theorems.hex_fb.hex_12.Thm_GlobalTheory_SimilBaseChange_pow_push
import Theorems.hex_83.hex_78.Thm_GlobalTheory_SimilBaseChange_eSec_push
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_SimilBaseChange_prod_eq_one
import Theorems.hex_03.hex_18.Thm_GlobalTheory_SimilBaseChange_eSec_powPr
import Theorems.hex_19.hex_54.Thm_GlobalTheory_SimilBaseChange_eSec_alMap
import Theorems.hex_29.hex_18.Thm_GlobalTheory_SimilBaseChange_comp_pow_of_pow_eq_one
import Theorems.hex_65.hex_f1.Thm_GlobalTheory_SimilBaseChange_eSec_pow
import Theorems.hex_54.hex_27.Thm_GlobalTheory_SimilBaseChange_cancel_mu
import Theorems.hex_89.hex_bc.Thm_GlobalTheory_SimilBaseChange_cancel_rho
import Theorems.hex_07.hex_5d.Thm_GlobalTheory_SimilBaseChange_row_move
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_1c.hex_a9.Thm_GlobalTheory_KeyPow_exists_isGrpPullback_pow
import Theorems.hex_1d.hex_06.Thm_GlobalTheory_KeyRow_comb_push
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_a8.hex_bd.Thm_GlobalTheory_KeyVia_appLE_cst
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_df.hex_04.Thm_GlobalTheory_RelBasis_gs_comp
import Theorems.hex_0f.hex_cb.Thm_GlobalTheory_SimilUnit_pow_eq_one_of_similitude
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_0b.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_gen_move
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
theorem _root_.solution {R' : Type} [CommRing R'] {x : KeyIn R} {x' : KeyIn R'} {f : R →+* R'} {φ u} {m N N' : ℕ}
    {al : Matrix (Fin 4) (Fin 4) ℤ} (hN : N' = N) (hm : N ≠ 0 → m ≠ 0) {b : Fin N → RR x m} {b' : Fin N' → RR x' m}
    {lam : Rˣ} (hal : al.transpose * al = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) (hx : KeyVia x' x f φ u)
    (hb : ∀ k, SecVia x' x φ u (b' k) (b (k.cast hN))) (H : CmpVal x m N al b lam) :
    CmpVal x' m N' al b' (Units.map f.toMonoidHom lam) := by
  subst hN
  obtain ⟨ξ, mu, w, Q, rho, h₁, h₂, hmu, hw, h₃, h₄, h₅⟩ := H
  choose ξ' hξ using fun I r => (((KeyVia.main R R' x x' f).2 φ u hx).2.1 (ξ I r)).exists
  obtain ⟨he, hg, F, hφ, hu, hrig, hth, -⟩ := hx
  have hu' := (isGen_iff u).1 hu
  obtain ⟨ψ, hψ, hc⟩ := KeyPow.exists_isGrpPullback_pow hφ (Out.powIsPowGrp x.P.A 4) (Out.powIsPowGrp x'.P.A 4)
  have hc' : ∀ c : Fin 4, (Out.powPr x'.P.A c).left ≫ φ = ψ ≫ (Out.powPr x.P.A c).left := hc
  have ha : ∀ I r, (alMap x' al r (ξ' I r)).left ≫ φ = ψ ≫ (alMap x al r (ξ I r)).left := fun I r =>
    KeyRow.comb_push hφ ψ hψ.1.w _ _ hc' (al r) (ξ I r) (ξ' I r) (hξ I r)
  have hwc : ∀ I k, Sum.elim (fun r => (alMap x' al r (ξ' I r)).left) (fun c => (Out.powPr x'.P.A c).left) k ≫ φ =
      ψ ≫ Sum.elim (fun r => (alMap x al r (ξ I r)).left) (fun c => (Out.powPr x.P.A c).left) k := by
    rintro I (r | c); exacts [ha I r, hc' c]
  choose w' hw' P using fun I => H1.exists_gen_move x.P.isLB x'.P.isLB u hu' _ _ _ ψ (hwc I) (w I) (hw I)
  have hmc : ∀ k : Fin 2, ![((𝟙 x'.P.A) ^ m).left, 𝟙 x'.P.A.left] k ≫ φ =
      φ ≫ ![((𝟙 x.P.A) ^ m).left, 𝟙 x.P.A.left] k :=
    Fin.forall_fin_two.2 ⟨pow_push hφ m, (Category.id_comp φ).trans (Category.comp_id φ).symm⟩
  obtain ⟨mu', hmu', Pm⟩ := H1.exists_gen_move x.P.isLB x'.P.isLB u hu' _ _ _ φ hmc mu hmu
  have Pr : PMaps u (K := PUnit) (fun _ => eSec x'.P.A) (fun _ => eSec x.P.A) (fun _ => 1) x'.rig x.rig (spMap f) :=
    (maps_iff u _ (fun _ => eSec x.P.A) _ x'.rig x.rig (spMap f) _ (rigPull_le φ (spMap f) he x.P.L)
      (fun _ => rfl)).1 hrig
  have h₂' : ∀ I c, (List.ofFn fun r : Fin 4 => ξ' I r ^ al r c).prod = 1 := fun I c =>
    prod_eq_one hφ (ξ I) (ξ' I) (hξ I) (fun r => al r c) (h₂ I c)
  refine ⟨ξ', mu', w', Q.map f, fun I => Units.map f.toMonoidHom (rho I), fun I I' hI p => ?_, h₂', hmu', hw',
    fun p J' hJ' => ?_, fun I => row_move (Q I) (fun j i h => (hth j i h).trans (by rw [pow_one])) hb hψ.1.w hc'
      (ha I) (P I) (h₄ I), ?_⟩
  · obtain ⟨r, hr⟩ := h₁ I I' hI (spMap f p)
    refine ⟨r, fun e => hr ?_⟩
    exact (congrArg (fun g => g p) (hξ I r)).symm.trans ((congrArg φ e).trans (congrArg (fun g => g p) (hξ I' r)))
  · let σ : (𝟙_ (Over (Sp R'))).left ⟶ (𝟙_ (Over (Sp R))).left := spMap f
    choose J hJ using fun χ : (𝟙_ (Over (Sp R'))).left ⟶ x.P.A.left => exists_chart x.P.isLB (χ p)
    obtain ⟨E₁, E₂⟩ := h₃ (σ p) _ (good_comp hJ σ)
    let W := fun χ : (𝟙_ (Over (Sp R'))).left ⟶ x'.P.A.left => gw u χ p (J (χ ≫ φ)) (J' χ)
    let T := Units.map (σ.stalkMap p).hom.toMonoidHom
    have vr : T (val x.rig (𝟙 _) (σ p) (fun χ => J (σ ≫ χ))) = W (eSec x'.P.A) ^ (1 : ℤ) * val x'.rig (𝟙 _) p J' := by
      refine (val_comp x.rig (𝟙 _) σ hJ).trans ((congrArg (fun r => val x.rig r p J)
        ((Category.comp_id σ).trans (Category.id_comp σ).symm)).trans
        ((val_move (fun _ => he) Pr (𝟙 _) p hJ hJ').trans ?_))
      rw [Fintype.prod_unique, Category.id_comp]
    have vm : ∀ (ζ : Pt x) (ζ' : Pt x'), ζ'.left ≫ φ = σ ≫ ζ.left → ζ'.left ≫ ((𝟙 x'.P.A) ^ m).left = eSec x'.P.A →
        T (val mu ζ.left (σ p) (fun χ => J (σ ≫ χ))) =
          (W (eSec x'.P.A) ^ (1 : ℤ) * W ζ'.left ^ (-(m : ℤ) ^ 2)) * val mu' ζ'.left p J' := fun ζ ζ' e e' => by
      refine (val_comp mu ζ.left σ hJ).trans ((congrArg (fun r => val mu r p J) e.symm).trans
        ((val_move hmc Pm ζ'.left p hJ hJ').trans ?_))
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Category.comp_id, e', W]
    refine ⟨?_, fun I => ?_⟩
    · have E := congrArg T E₁
      rw [map_zpow, vr] at E
      exact cancel_mu m _ _ _ ((vm η[x.P.A] η[x'.P.A] he (eSec_pow x' m)).symm.trans E)
    · haveI := x'.P.isAb.comm
      have hm' : m ≠ 0 := hm (fun h => by subst h; exact (I 0).elim0)
      have hk : ∀ r, ξ' I r ^ m = 1 := SimilUnit.pow_eq_one_of_similitude m hm' al hal (ξ' I) fun c => by
        simpa only [List.prod_ofFn] using h₂' I c
      have vw : T (val (w I) (eSec (Out.powObj x.P.A 4)) (σ p) (fun χ => J (σ ≫ χ))) =
          ((∏ r, W (ξ' I r).left ^ (1 : ℤ)) * ∏ _c : Fin 4, W (eSec x'.P.A) ^ (-(m : ℤ))) *
            val (w' I) (eSec (Out.powObj x'.P.A 4)) p J' := by
        refine (val_comp (w I) _ σ hJ).trans ((congrArg (fun r => val (w I) r p J) (eSec_push hψ).symm).trans
          ((val_move (hwc I) (P I) _ p hJ hJ').trans ?_))
        rw [Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, eSec_alMap, eSec_powPr, W]
      have hq : (σ.stalkMap p).hom (gs (𝟙_ (Over (Sp R))).hom (σ p) ⊤ (cst (𝟙 (Sp R)) ⊤ (rho I))) =
          gs (𝟙_ (Over (Sp R'))).hom p ⊤ (cst (𝟙 (Sp R')) ⊤ (f (rho I))) :=
        (RelBasis.gs_comp σ _ p ⊤ trivial _).symm.trans ((congrArg (fun r => gs r p ⊤ _)
          ((Category.comp_id σ).trans (Category.id_comp σ).symm)).trans
          ((gs_appLE σ ⊤ ⊤ le_top (𝟙 _) p trivial _).symm.trans
          (congrArg (gs (𝟙 _) p ⊤) (KeyVia.appLE_cst f (𝟙 (Sp R)) (𝟙 (Sp R'))
            ((Category.comp_id σ).trans (Category.id_comp σ).symm) le_top _))))
      refine cancel_rho m (W (eSec x'.P.A)) _ _ (fun r => W (ξ' I r).left) _ _ ?_
      have E := (congrArg (σ.stalkMap p).hom (E₂ I)).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) hq rfl))
      refine Eq.trans (congrArg Units.val (Eq.symm (?_ : T (val (w I) (eSec (Out.powObj x.P.A 4)) (σ p)
        (fun χ => J (σ ≫ χ)) ^ (m ^ 2) * ∏ r, val mu (ξ I r).left (σ p) (fun χ => J (σ ≫ χ))) = _))) (E.trans (congrArg _ (congrArg Units.val
        ((map_zpow T _ _).trans (congrArg (· ^ _) vr)))))
      refine (map_mul T _ _).trans (congrArg₂ (· * ·) ((map_pow T _ _).trans (congrArg (· ^ _) vw))
        ((map_prod T _ _).trans (Finset.prod_congr rfl fun r _ => ?_)))
      exact vm _ _ (hξ I r) (comp_pow_of_pow_eq_one x' _ (hk r))
  · show f lam = _
    rw [h₅, map_mul, map_pow, map_prod, RingHom.map_det]
    simp only [map_pow]
    rfl
end GlobalTheory.SimilBaseChange
