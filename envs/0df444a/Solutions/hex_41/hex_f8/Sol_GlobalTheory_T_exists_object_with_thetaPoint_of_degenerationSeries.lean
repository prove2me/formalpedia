-- Prove2me | solution 1 for GlobalTheory.T.exists_object_with_thetaPoint_of_degenerationSeries
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:02:21.76837+00:00
-- url     : https://prove2.me/submissions/aebc7eb8-b906-4dcf-8c47-b27589a1452f

import Mathlib
import Definitions.hex_ce.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsObjectWithThetaPointOfDegenerationSeries
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsObjectWithThetaPointOfDegenerationSeriesStatement
import Theorems.hex_34.hex_61.Thm_GlobalTheory_CM_PAT_exists_of_sabMap
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_CM_PAT_exists_pullback
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_fc.hex_b7.Thm_GlobalTheory_CosetGood_exists_unitBall
import Theorems.hex_90.hex_52.Thm_GlobalTheory_CosetGood_subsingleton_of_labels
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_70.hex_be.Thm_GlobalTheory_Ex_OneLevel_compat_of_not_dvd
import Theorems.hex_aa.hex_e4.Thm_GlobalTheory_Ex_OneLevel_eval_mul_of_isHomogeneous
import Theorems.hex_0b.hex_4a.Thm_GlobalTheory_Ex_OneLevel_tx_scale
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_79.hex_e5.Thm_GlobalTheory_Ex_SerBase_not_allC_false
import Theorems.hex_7d.hex_fe.Thm_GlobalTheory_Ex_Specialise_detCond_reduce
import Theorems.hex_b0.hex_f5.Thm_GlobalTheory_Ex_Specialise_exists_eq_smul_of_dvd
import Theorems.hex_4f.hex_4c.Thm_GlobalTheory_Ex_Specialise_exists_pat
import Theorems.hex_9f.hex_ae.Thm_GlobalTheory_Ex_Specialise_exists_root
import Theorems.hex_9d.hex_18.Thm_GlobalTheory_Ex_Specialise_isThetaPt_reduce
import Theorems.hex_68.hex_71.Thm_GlobalTheory_Ex_Specialise_map_unitOn
import Theorems.hex_43.hex_13.Thm_GlobalTheory_Ex_Specialise_preHom_bijective
import Theorems.hex_9a.hex_63.Thm_GlobalTheory_Ex_Specialise_pushHom_bijective
import Theorems.hex_90.hex_b9.Thm_GlobalTheory_Ex_Specialise_unitOn_bijective
import Theorems.hex_73.hex_37.Thm_GlobalTheory_Ex_ThetaDescent_appTop_fnA
import Theorems.hex_8c.hex_c6.Thm_GlobalTheory_Ex_ThetaDescent_appTop_injective
import Theorems.hex_cb.hex_3e.Thm_GlobalTheory_Ex_ThetaDescent_exists_embedding
import Theorems.hex_68.hex_d6.Thm_GlobalTheory_Ex_ThetaDescent_exists_spread
import Theorems.hex_62.hex_8f.Thm_GlobalTheory_Ex_ThetaDescent_exists_tateIso_of_level
import Theorems.hex_7e.hex_ca.Thm_GlobalTheory_Ex_ThetaDescent_fnA_bijective
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_Ex_UnitNorm_norms_of_arc_input
import Theorems.hex_d0.hex_4c.Thm_GlobalTheory_Ex_charZero_of_isPrimitiveRoot
import Theorems.hex_e4.hex_73.Thm_GlobalTheory_Ex_existsUnique_twRel
import Theorems.hex_96.hex_52.Thm_GlobalTheory_Ex_exists_complete_isAlgClosed_cExt
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_8b.hex_0f.Thm_GlobalTheory_FullPoint_eta_smul
import Theorems.hex_17.hex_36.Thm_GlobalTheory_FullPoint_exists_eq_nsmul
import Theorems.hex_90.hex_56.Thm_GlobalTheory_FullPoint_exists_isFibre
import Theorems.hex_12.hex_8b.Thm_GlobalTheory_FullPoint_exists_sab
import Theorems.hex_33.hex_5e.Thm_GlobalTheory_FullPoint_exists_tateIso_up
import Theorems.hex_91.hex_33.Thm_GlobalTheory_FullPoint_fullAt_iff
import Theorems.hex_aa.hex_d0.Thm_GlobalTheory_FullPoint_lbIso_of_rosatiAdj
import Theorems.hex_66.hex_05.Thm_GlobalTheory_FullPoint_spMap_inj
import Theorems.hex_8f.hex_3f.Thm_GlobalTheory_LN_cDvr_iff
import Theorems.hex_dd.hex_57.Thm_GlobalTheory_LieExt_detCond_extend
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_LiePull_lieMult_pull
import Theorems.hex_ba.hex_b6.Thm_GlobalTheory_NormRos_exists_gen_rosati
import Theorems.hex_a9.hex_9b.Thm_GlobalTheory_ObjComp_objMap_cancel
import Theorems.hex_f2.hex_b8.Thm_GlobalTheory_ObjComp_objMap_comp
import Theorems.hex_6f.hex_ae.Thm_GlobalTheory_ObjMaps_id_comp_cancel
import Theorems.hex_49.hex_f2.Thm_GlobalTheory_ObjPull_pushEquiv_symm_left
import Theorems.hex_6b.hex_f4.Thm_GlobalTheory_T_abelianPartValues_of_expansionLaws
import Theorems.hex_de.hex_e8.Thm_GlobalTheory_T_abelianPartValues_torsion_pairing_separation_integral
import Theorems.hex_3d.hex_c0.Thm_GlobalTheory_T_cone_closure_arc_of_integral_image_reduction_alt
import Theorems.hex_3a.hex_a7.Thm_GlobalTheory_T_degenerationValues_int_of_admissibleBase
import Theorems.hex_03.hex_63.Thm_GlobalTheory_T_exists_complete_discreteValuationRing_of_mem_closure_cones_alt
import Theorems.hex_49.hex_6c.Thm_GlobalTheory_T_families_values_correspond
import Theorems.hex_f5.hex_3c.Thm_GlobalTheory_T_moduli_model_ultrametric_points
import Theorems.hex_82.hex_52.Thm_GlobalTheory_T_thetaCoordinates_exist_unique_separate_points
import Theorems.hex_c1.hex_71.Thm_GlobalTheory_T_theta_constants_eq_degeneration_series
import Theorems.hex_3f.hex_02.Thm_GlobalTheory_T_theta_series_identity_principle_complex_points
import Theorems.hex_cc.hex_34.Thm_GlobalTheory_T_torus_torsion_points_correspond_values
import Theorems.hex_1e.hex_32.Thm_GlobalTheory_T_uniformisation_torsion_identification_with_pairing
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_da.hex_e8.Thm_GlobalTheory_TateRoot_exists_tateIso_zeta_eq
import Theorems.hex_39.hex_f0.Thm_GlobalTheory_ThetaBaseChange_isThetaPt_pull
import Theorems.hex_f4.hex_f5.Thm_GlobalTheory_ThetaCharts_exists_charts
import Theorems.hex_1a.hex_fe.Thm_GlobalTheory_ThetaClosure_exists_lift_of_finite
import Theorems.hex_9a.hex_0b.Thm_GlobalTheory_ThetaClosure_exists_residue
import Theorems.hex_6b.hex_1e.Thm_GlobalTheory_ThetaClosure_finiteType_of_qproj
import Theorems.hex_f6.hex_91.Thm_GlobalTheory_ThetaClosure_theta_iff
import Theorems.hex_56.hex_4b.Thm_GlobalTheory_ThetaPtUp_isThetaPt_iff
import Theorems.hex_17.hex_cb.Thm_GlobalTheory_ValuesExist_exists_integral_values
import Theorems.hex_7f.hex_9e.Thm_GlobalTheory_eval_twist_tx_eq_zero_of_aeval_arcTx
import Theorems.hex_3f.hex_eb.Thm_GlobalTheory_exists_mulEquiv_of_isGrpPullback
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_exists_sabMap_of_isProper_of_lbIso
import Theorems.hex_12.hex_66.Thm_GlobalTheory_isAbelianScheme_of_unif_of_subsingleton
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_e2.hex_f2.Thm_GlobalTheory_moduli_rep_of_base
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_3e.hex_95.Thm_P2M_GlobalTheory_LevCover_spMap_comp___b854f9bdcdc0
import Theorems.hex_fa.hex_44.Thm_P2M_GlobalTheory_ObjPull_toUnit_left__451ae05f1437
import Theorems.hex_95.hex_da.Thm_P2M_GlobalTheory_T_exists_field_of_isIntegral_image__4fafb0d6e24d
import Theorems.hex_1f.hex_dd.Thm_P2M_GlobalTheory_ThetaClosure_eval__smul_42e3a23f4467
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qk_equiv_refl
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.Ex.ThetaDescent
set_option maxHeartbeats 800000
theorem exists_full (hL : Laws) (hB : SecBaseChangeAnySt) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {D : Datum H} {l : Geo.Tor.Level H} {B F K κ : Type} [CommRing B] {bs : Base l B} [Field F] [Field K] [IsAlgClosed K]
    [CharZero K] [Field κ] {S : Scheme.{0}} (sF : S ⟶ Sp F) [LocallyOfFiniteType sF] (e : B →+* F) {sB : S ⟶ Sp B}
    (hs : sB = sF ≫ spMap e) (oF : Obj D l bs sB) (b : F →+* K) (i : K →+* κ) (y : Sp κ ⟶ S)
    (hy : y ≫ sF = spMap (i.comp b)) (o' : Full D κ) (φ : o'.P.A.left ⟶ oF.t.G.left)
    (cart : IsGrpPullback o'.P.A oF.t.G y φ) (lb : LBIso o'.P.L (oF.t.PP.L.pull φ))
    (hact : letI := H.starRing; ∀ x, (o'.oa.act x).left ≫ φ = φ ≫ (oF.t.act.act x).left)
    (m : ℕ) (hm : Odd m) (z : K) (v : D.La → K) (hz : (o'.I.ζ (m ^ 2) : κ) = i z) (hv : o'.Theta m fun x => i (v x)) :
    ∃ o : Full D K, o.ρ = b (e bs.ρ) ∧ (o.I.ζ (m ^ 2) : K) = z ∧ o.Theta m v := by
  letI := H.starRing
  have hG := hL.globalFns
  have hN : 0 < m ^ 2 := pow_pos hm.pos 2
  let P := objPolAV oF
  haveI := D.fin
  haveI := D.proj
  haveI : Module.Finite ℤ D.La := Module.Finite.trans (𝓞 E) D.La
  haveI : Module.Flat ℤ D.La := Module.Flat.trans ℤ (𝓞 E) D.La
  haveI : Module.Free ℤ D.La := inferInstance
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian sF
  haveI : IsLocallyNoetherian (Sp K) := inferInstanceAs (IsLocallyNoetherian (Spec _))
  have hu : IsUnit (m : Γ(S, ⊤)) := by
    have := ((bs.unit m hm.pos).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom).map sB.appTop.hom
    rwa [map_natCast, map_natCast] at this
  let Φ := ObjPull.pushEquiv cart (baseOver (Sp κ))
  have p' : ∀ a, o'.I.ev (m ^ 2) a ^ m ^ 2 = 1 := fun a => (o'.I.onto _ hN _).2 ⟨a, rfl⟩
  have p'' : ∀ a, Φ (o'.I.ev (m ^ 2) a) ^ m ^ 2 = 1 := fun a => by rw [← map_pow, p', map_one]
  obtain ⟨A, _, _, j, s, k, t, J, xA, hj, hjk, hsk, hJ, ht, hx, hth⟩ := exists_spread hG hB sF P b i (𝟙 _ ≫ y)
    ((Category.assoc _ _ _).trans ((Category.id_comp _).trans hy)) m hm hu (fun a => Φ (o'.I.ev (m ^ 2) a))
    (fun a c => by rw [o'.I.add]; exact map_mul Φ _ _) p'' v
    ((ThetaPtUp.isThetaPt_iff (P₀ := P) cart lb (fun _ => rfl) p' _).1 hv)
  haveI : IsDominant (spMap j) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical j).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot j).1 hj]; exact bot_le)⟩
  haveI := oF.proper
  have inj : ∀ p q : Over.mk t ⟶ oF.t.G, J ≫ p = J ≫ q → p = q := fun p q h => Over.OverMorphism.ext
    (ext_of_isDominant_of_isSeparated (X := Sp A) oF.t.G.hom ((Over.w p).trans (Over.w q).symm) (spMap j)
      (hJ ▸ congrArg CommaMorphism.left h))
  have aadd : ∀ a c, xA (a + c) = xA a * xA c := fun a c => inj _ _ (by
    erw [MonObj.comp_mul, hx, hx, hx, o'.I.add]; exact map_mul Φ _ _)
  have apow : ∀ a, xA a ^ m ^ 2 = 1 := fun a => inj _ _ (by
    erw [MonObj.comp_pow, hx, MonObj.comp_one]; exact p'' a)
  have alin : ∀ (c : 𝓞 E) a, xA (c • a) = xA a ≫ oF.t.act.act c := fun c a => inj _ _ (by
    erw [← Category.assoc, hx, hx, o'.I.lin]
    apply Over.OverMorphism.ext
    show (_ ≫ (o'.oa.act c).left) ≫ φ = (_ ≫ φ) ≫ _
    rw [Category.assoc, hact, Category.assoc])
  have hzp : IsPrimitiveRoot z (m ^ 2) := IsPrimitiveRoot.of_map_of_injective (f := i)
    (hz ▸ IsPrimitiveRoot.coe_units_iff.2 (o'.I.ζ_prim _ hN)) i.injective
  obtain ⟨zu, rfl⟩ := hzp.isUnit hN.ne'
  have aweil : ∀ a c, WeilIs oF.t.G oF.t.PP.L (m ^ 2 : ℕ) (xA a) (xA c)
      (unitOn (Units.map k.toMonoidHom zu ^ D.EF a c)) := fun a c => by
    obtain ⟨w, hw, -⟩ := (hL.weil S P (m ^ 2) (Over.mk t)).1 _ _ (apow a) (apow c)
    have w₁ := CommPairing.weilIs_pull hG P.isAb P.isLB J hw
    rw [hx, hx] at w₁
    have w₂ := (weilIs_grpPullback_of_comm _ _ oF.t.G o'.P.A y φ _ _ oF.t.PP.isLB o'.P.isLB cart lb (baseOver _) _ _ _
      (Φ (o'.I.ev (m ^ 2) a)) (Φ (o'.I.ev (m ^ 2) c)) _ rfl rfl).1 (o'.I.isom _ hN a c)
    have w₃ := ((hL.weil S P (m ^ 2) _).1 _ _ (p'' a) (p'' c)).unique w₁ w₂
    have e₁ : o'.I.ζ (m ^ 2) = Units.map j.toMonoidHom (Units.map k.toMonoidHom zu) :=
      Units.ext (hz.trans (RingHom.congr_fun hjk _).symm)
    rw [e₁, ← map_zpow, hJ] at w₃
    have e₂ : w = unitOn (Units.map k.toMonoidHom zu ^ D.EF a c) :=
      Units.ext (appTop_injective hj ((congrArg Units.val w₃).trans (appTop_fnA j _).symm))
    exact e₂ ▸ hw
  have hsb : s.comp (k.comp b) = b := RingHom.ext fun c => hsk _
  obtain ⟨o, ⟨mp⟩⟩ := obj_pull E H D l B B bs bs (RingHom.id B) S _ sB (spMap (b.comp e)) (spMap s ≫ t) rfl rfl (by
    rw [hs, Category.assoc, ← Category.assoc t, ht, ← Category.assoc, ← spMap_comp, hsb, ← spMap_comp, ← spMap_comp,
      RingHom.comp_id]) oF
  have lb₁ : LBIso o.t.PP.L (oF.t.PP.L.pull mp.cm.F) := by
    obtain ⟨w, hw, -⟩ := mp.lin
    exact ⟨w, hw⟩
  obtain ⟨hdet, I, -⟩ := o.geom K (𝟙 _) (b.comp e) (Category.id_comp _)
  let Ψ := ObjPull.pushEquiv mp.cart (baseOver (Sp K))
  let J₀ : Over.mk (𝟙 _ ≫ spMap s ≫ t) ⟶ Over.mk t := Over.homMk (spMap s) (Category.id_comp _).symm
  let x₁ : D.La → (baseOver (Sp K) ⟶ o.t.G) := fun a => Ψ.symm (J₀ ≫ xA a)
  have hx₁ : ∀ a, (J₀ ≫ xA a).left = (x₁ a).left ≫ mp.cm.F := fun a =>
    (ObjPull.pushEquiv_symm_left mp.cart (baseOver (Sp K)) _).symm
  have p₁ : ∀ a, x₁ a ^ m ^ 2 = 1 := fun a => by
    refine (map_pow Ψ.symm _ _).symm.trans ?_
    erw [← MonObj.comp_pow, apow, MonObj.comp_one]
    exact map_one _
  obtain ⟨I₁, hI₁, hI₂⟩ := exists_tateIso_of_level l I hN
    (fun p q c c' hp hq h h' => by
      have := ((hL.weil _ (objPolAV o) (m ^ 2) _).1 _ _ hp hq).unique h h'
      exact Units.ext ((fnA_bijective K).1 (congrArg Units.val this)))
    zu (IsPrimitiveRoot.coe_units_iff.1 hzp) x₁
    (fun a c => by
      refine Eq.trans ?_ (map_mul Ψ.symm _ _)
      exact congrArg Ψ.symm ((congrArg (J₀ ≫ ·) (aadd a c)).trans (MonObj.comp_mul _ _ _)))
    (fun c a => Ψ.injective (Over.OverMorphism.ext (by
      change (x₁ _).left ≫ mp.cm.F = ((x₁ a).left ≫ (o.t.act.act c).left) ≫ mp.cm.F
      rw [Category.assoc, mp.act, ← Category.assoc, ← hx₁, ← hx₁, alin]
      rfl)))
    p₁
    (fun a c => by
      refine (weilIs_grpPullback_of_comm _ _ oF.t.G o.t.G _ mp.cm.F _ _ oF.t.PP.isLB o.t.PP.isLB mp.cart lb₁ (baseOver _)
        _ _ _ _ _ _ (hx₁ a) (hx₁ c)).2 ?_
      have w₁ := CommPairing.weilIs_pull hG P.isAb P.isLB J₀ (aweil a c)
      have e₁ : Units.map s.toMonoidHom (Units.map k.toMonoidHom zu ^ D.EF a c) = zu ^ D.EF a c := by
        rw [map_zpow]
        exact congrArg (· ^ _) (Units.ext (hsk _))
      exact (congrArg (WeilIs oF.t.G oF.t.PP.L _ _ _)
        (Units.ext ((appTop_fnA s _).trans (congrArg (fun q : Kˣ => fnA q.val) e₁)))).mp w₁)
  let oa : (objPolAV o).OAct (𝓞 E) :=
    { o.t.act.toRingAct with
      rosati := fun a _ => ⟨⊤, trivial, by
        obtain ⟨u, hu⟩ := GlobalTheory.NormRos.exists_gen_rosati o.t.PP.isLB _ _ (o.t.adj a)
        exact ⟨_, DVR.pullGen_isGen _ _ _ _ hu _⟩⟩ }
  refine ⟨⟨objPolAV o, oa, o.t.prim, b (e bs.ρ), by
    rw [← map_pow, ← map_pow, bs.ρ_sq, map_neg, map_neg, map_natCast, map_natCast], hdet, I₁, ‹_›⟩, rfl,
    congrArg Units.val hI₁, ?_⟩
  haveI : IsAffine (Over.mk t).left := inferInstanceAs (IsAffine (Spec _))
  haveI : IsAffine (Over.mk (𝟙 _ ≫ spMap s ≫ t)).left := inferInstanceAs (IsAffine (Spec _))
  have w₁ := ThetaBaseChange.isThetaPt_pull P hB J₀ hth
  have e₁ : I₁.ev (m ^ 2) = x₁ := funext hI₂
  have e₂ : (fun a => J₀.left.appTop.hom (fnA (k (v a)))) = fun a => fnOf (v a) := funext fun a =>
    (appTop_fnA s _).trans (congrArg fnA (hsk _))
  rw [e₂] at w₁
  change IsThetaPt (objPolAV o) m (I₁.ev (m ^ 2)) _
  rw [e₁]
  exact (ThetaPtUp.isThetaPt_iff (P₀ := P) (P := objPolAV o) mp.cart lb₁ hx₁ p₁ _).2 w₁
end GlobalTheory.Ex.ThetaDescent
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.FullPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem exists_obj (laws : Laws) (l : Geo.Tor.Level H) {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (o : Full D K)
    (b : Base l K) (hρ : b.ρ = o.ρ) (hζ : b.ζ = o.I.ζ l.A) :
    ∃ ob : Obj D l b (𝟙 (Sp K)), ∀ {B : Type} [CommRing B] {b' : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
      (ob' : Obj D l b' s) (y : Sp K ⟶ S), Nonempty (ObjMap ob ob' y) ↔ IsFibre ob' y o := by
  letI := H.starRing
  have hM : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  obtain ⟨⟨L, rig, hL, hrig⟩, cub, rfl, sym⟩ := exists_sab laws o
  obtain ⟨f, hf, e, he, hfe⟩ : ∃ f ∈ l.Mb, ∃ e ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E), f + e = 1 :=
    Submodule.mem_sup.1 (by rw [l.coprime]; trivial)
  have h2 : ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
      o.I.ev l.M a = o.I.ev l.M (e • a) := fun a ha => by
    obtain ⟨c, hc⟩ := exists_eq_nsmul l l.prod hf ha
    have h1 : a = e • a + l.M • c := by rw [← hc, ← add_smul, add_comm, hfe, one_smul]
    conv_lhs => rw [h1]
    rw [o.I.add, (o.I.ker _ hM _).2 ⟨c, rfl⟩, _root_.mul_one]
  let t : SAB H (Sp K) :=
    { G := o.P.A, semi := isSemiAbelian_of_isAbelianScheme _ o.P.isAb, act := ofRingAct o.oa.toRingAct
      PP := ⟨o.P.L, rig, hL, hrig⟩, cub := cub, sym := sym
      adj := fun a => lbIso_of_rosatiAdj o.P.isLB (o.oa.rosati a), prim := o.prim }
  refine ⟨{ t := t, proper := o.P.isAb.proper, ample := o.P.ample, ktriv := o.P.ktriv
            eta := fun a => o.I.ev l.M (e • a)
            eta_add := fun a c => by rw [smul_add]; exact o.I.add _ _ _
            eta_ker := fun a ha => (o.I.ker _ hM _).2
              (exists_eq_nsmul l (by rw [mul_comm]; exact l.prod) he ha)
            etaA := o.I.ev l.A
            etaA_add := o.I.add _
            etaA_ker := fun a => (o.I.ker _ l.A_pos _).2 ⟨a, rfl⟩
            geom := ?_ }, fun ob' y => ⟨?_, ?_⟩⟩
  · intro k _ _ x β hx
    obtain rfl : x = spMap β := (Category.comp_id x).symm.trans hx
    have := o.P.isAb.smooth
    refine ⟨by rw [hρ]; exact LieExt.detCond_extend D β o.P.A _ o.det, ?_⟩
    obtain ⟨I', hζ', hev⟩ := exists_tateIso_up laws o.P o.oa.act β (x := 𝟙 _) (x' := spMap β) (toUnit _)
      (ObjPull.toUnit_left' _) o.I
    refine ⟨I', by rw [hζ', hζ], fun a => (hev _ _).symm, fun a ha => Eq.trans ?_ (hev _ _).symm⟩
    rw [h2 a ha]
  · rintro ⟨m⟩
    obtain ⟨w, hw, -⟩ := m.lin
    refine ⟨m.cm.F, m.cart, ⟨w, hw⟩, m.act, m.etaA, fun v hv => ?_⟩
    rw [h2 v hv]
    exact m.eta v
  · rintro ⟨φ, h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨m, rfl⟩ := exists_sabMap_of_isProper_of_lbIso laws.globalFns E H _ _ ob'.t t y φ ob'.proper h₁ h₂ h₃
    refine ⟨⟨m, fun v => ?_, h₄⟩⟩
    rw [← eta_smul ob' (e := e) (by rw [← hfe, add_sub_cancel_right]; exact hf) v]
    exact h₅ _ (Submodule.smul_mem_smul he trivial)
end GlobalTheory.FullPoint
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.FullPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem existsUnique_point (laws : Laws) {l : Geo.Tor.Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O]
    {β : O →+* c.F} (Y : Model Xo c β) {K : Type} [Field K] [IsAlgClosed K] (bF : c.F →+* K) (o : Full D K)
    (hρ : ∀ r : c.F, (r : ℂ) = H.rt0 → o.ρ = bF r) (hζ : ∀ z : c.F, (z : ℂ) = zeta l.A → (o.I.ζ l.A : K) = bF z) :
    ∃! y : Sp K ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap bF ∧ IsFibre Y.oF y o := by
  have : CharZero K := (RingHom.charZero_iff bF.injective).1 inferInstance
  let b : Base l K :=
    { unit := fun n hn => IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn.ne'), ρ := o.ρ, ρ_sq := o.ρ_sq, ζ := o.I.ζ l.A
      ζ_prim := (o.I.ζ_prim _ l.A_pos).map_of_injective (f := Units.coeHom K) Units.val_injective }
  obtain ⟨ob, hob⟩ := exists_obj laws l o b rfl rfl
  let i : KA l →+* c.F := (IntermediateField.inclusion c.le).toRingHom
  obtain ⟨f, ⟨hf, ⟨m⟩⟩, hu⟩ := moduli_rep_of_base ObjMaps.id_comp_cancel E H D l Xo K b (bF.comp i) (Sp K) (𝟙 _) ob
    inferInstance (hρ _ rfl).symm (hζ _ rfl).symm
  rw [Category.id_comp, spMap_comp] at hf
  let y : Sp K ⟶ Xo.XF c := pullback.lift f (spMap bF) hf
  have hy : y ≫ pullback.fst _ _ = f := pullback.lift_fst _ _ _
  refine ⟨y, ⟨pullback.lift_snd _ _ _, (hob _ _).1 ?_⟩, fun y' ⟨h₁, h₂⟩ => ?_⟩
  · rw [← hy] at m
    obtain ⟨m', -⟩ := ObjComp.objMap_cancel Y.m0 m
    exact ⟨m'⟩
  · obtain ⟨m'⟩ := (hob _ _).2 h₂
    obtain ⟨m'', -⟩ := ObjComp.objMap_comp Y.m0 m'
    refine pullback.hom_ext ((hu _ ⟨?_, ⟨m''⟩⟩).trans hy.symm) (h₁.trans (pullback.lift_snd _ _ _).symm)
    rw [Category.id_comp, spMap_comp, Category.assoc, pullback.condition, ← Category.assoc, h₁]
end GlobalTheory.FullPoint
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
theorem GlobalTheory.FullPoint.fullAt_existsUnique_exists_ext : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K : Type) [Field K] [IsAlgClosed K] (bF : c.F →+* K), (∀ o : Full D K, (∀ r : c.F, (r : ℂ) = H.rt0 → o.ρ = bF r) → (∀ z : c.F, (z : ℂ) = zeta l.A → (o.I.ζ l.A : K) = bF z) → ∃! y : Sp K ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap bF ∧ FullAt Y y o) ∧ (∀ y : Sp K ⟶ Xo.XF c, ∃ o, FullAt Y y o) ∧ ∀ (K' : Type) [Field K'] (f : K →+* K') y o o', FullAt Y y o → FullExt f o o' → FullAt Y (spMap f ≫ y) o' := by
  intro hv _ _ _ _ _ _ E _ _ _ H D l Xo c W₀ Y K _ _ bF
  refine ⟨fun o hρ hζ => ?_, fun y => ?_, fun K' _ f y o o' h h' => ?_⟩
  · obtain ⟨y, ⟨h₁, h₂⟩, hu⟩ := FullPoint.existsUnique_point hv.1.1 Y bF o hρ hζ
    refine ⟨y, ⟨h₁, (FullPoint.fullAt_iff Y y o).2 ⟨h₂, fun f hf => ?_⟩⟩,
      fun y' h => hu y' ⟨h.1, ((FullPoint.fullAt_iff Y y' o).1 h.2).1⟩⟩
    rw [pullback.condition, ← Category.assoc, h₁, ← spMap_comp] at hf
    obtain rfl := FullPoint.spMap_inj hf
    exact ⟨hρ _ rfl, hζ _ rfl⟩
  · obtain ⟨o, h⟩ := FullPoint.exists_isFibre Y.oF y
    exact ⟨o, (FullPoint.fullAt_iff Y y o).2 h⟩
  · obtain ⟨hρ, hζ, ψ, g₁, g₂, g₃, g₄⟩ := h'
    obtain ⟨h₁, h₂⟩ := (FullPoint.fullAt_iff Y y o).1 h
    refine (FullPoint.fullAt_iff Y _ o').2 ⟨FullPoint.IsFibre.ext f h₁ ψ g₁ g₂ g₃ g₄, fun g hg => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : KA l →+* K, y ≫ pullback.fst _ _ ≫ Xo.s = spMap j :=
      ⟨(Spec.preimage (y ≫ pullback.fst _ _ ≫ Xo.s)).hom, (Spec.map_preimage _).symm⟩
    rw [Category.assoc, hj, ← spMap_comp] at hg
    obtain rfl := FullPoint.spMap_inj hg
    rw [hρ, hζ _ l.A_pos, (h₂ j hj).1, (h₂ j hj).2]
    exact ⟨rfl, rfl⟩
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.fullTorsionObject_existsUnique_moduliPoint : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K : Type) [Field K] [IsAlgClosed K] (bF : c.F →+* K), (∀ o : Full D K, (∀ r : c.F, (r : ℂ) = H.rt0 → o.ρ = bF r) → (∀ z : c.F, (z : ℂ) = zeta l.A → (o.I.ζ l.A : K) = bF z) → ∃! y : Sp K ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap bF ∧ FullAt Y y o) ∧ (∀ y : Sp K ⟶ Xo.XF c, ∃ o, FullAt Y y o) ∧ ∀ (K' : Type) [Field K'] (f : K →+* K') y o o', FullAt Y y o → FullExt f o o' → FullAt Y (spMap f ≫ y) o' := by
  first | exact @GlobalTheory.FullPoint.fullAt_existsUnique_exists_ext | exact GlobalTheory.FullPoint.fullAt_existsUnique_exists_ext | (intros; apply GlobalTheory.FullPoint.fullAt_existsUnique_exists_ext <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex.ThetaDescent
theorem exists_full_of_theta_in_subfield : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K κ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field κ] [IsAlgClosed κ] (i : K →+* κ) (m : ℕ) (ρ z : K) (v : D.La → K) (o' : Full D κ), Odd m → Compat H (m ^ 2) z ρ → o'.ρ = i ρ → (o'.I.ζ (m ^ 2) : κ) = i z → o'.Theta m (fun x => i (v x)) → ∃ o : Full D K, o.ρ = ρ ∧ (o.I.ζ (m ^ 2) : K) = z ∧ o.Theta m v := by
  intro hv h6 hU hX hT hE hA E _ _ _ H D l Xo c W₀ Y K κ _ _ _ _ _ i m ρ z v o' hm _ hρ hz hth
  haveI := c.fin
  have hr : H.rt0 ∈ c.F := c.le (baseKA l).ρ.2
  have hζ : zeta l.A ∈ c.F := c.le (baseKA l).ζ.2
  obtain ⟨b, hb⟩ := exists_embedding H c.F hr ρ (i.injective (by rw [map_pow, ← hρ, o'.ρ_sq, map_neg, map_natCast]))
  have hp : IsPrimitiveRoot (i (b ⟨_, hζ⟩)) l.A :=
    ((IsPrimitiveRoot.of_map_of_injective (f := c.F.val.toRingHom) (ζ := ⟨_, hζ⟩)
      (Complex.isPrimitiveRoot_exp l.A l.A_pos.ne') Subtype.val_injective).map_of_injective
        b.injective).map_of_injective i.injective
  obtain ⟨I, hI⟩ := GlobalTheory.TateRoot.exists_tateIso_zeta_eq E H D l κ _ _ _ o'.I l.A _ l.A_pos hp
  obtain ⟨y, ⟨hy, φ, h₁, h₂, h₃, -⟩, -⟩ := (GlobalTheory.T.fullTorsionObject_existsUnique_moduliPoint hv h6 hU hX hT hE hA E H D l Xo c W₀ Y κ (i.comp b)).1
    { o' with I := I } (fun r h => by
      obtain rfl : r = ⟨_, hr⟩ := Subtype.ext h
      exact hρ.trans (congrArg i hb.symm)) (fun r h => by
      obtain rfl : r = ⟨_, hζ⟩ := Subtype.ext h
      exact hI)
  haveI := Xo.smooth
  haveI : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim Xo.s
  obtain ⟨o, h₄, h₅⟩ := exists_full hv.1.1 hv.1.2.1.secBaseChangeAny (pullback.snd _ _)
    (IntermediateField.inclusion c.le).toRingHom pullback.condition Y.oF b i y hy o' φ h₁ h₂ h₃ m hm z v hz hth
  exact ⟨o, h₄.trans hb, h₅⟩
end GlobalTheory.Ex.ThetaDescent
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_fullObject_of_thetaPoint_in_algClosed_subfield : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K κ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field κ] [IsAlgClosed κ] (i : K →+* κ) (m : ℕ) (ρ z : K) (v : D.La → K) (o' : Full D κ), Odd m → Compat H (m ^ 2) z ρ → o'.ρ = i ρ → (o'.I.ζ (m ^ 2) : κ) = i z → o'.Theta m (fun x => i (v x)) → ∃ o : Full D K, o.ρ = ρ ∧ (o.I.ζ (m ^ 2) : K) = z ∧ o.Theta m v := by
  first | exact @GlobalTheory.Ex.ThetaDescent.exists_full_of_theta_in_subfield | exact GlobalTheory.Ex.ThetaDescent.exists_full_of_theta_in_subfield | (intros; apply GlobalTheory.Ex.ThetaDescent.exists_full_of_theta_in_subfield <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.Ex.Specialise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem exists_tateIso (h₁ : Laws) {B : Scheme.{0}} [IsLocallyNoetherian B] (P : PolAV B) (act : 𝓞 E → (P.A ⟶ P.A))
    {C κ : Type} [Field C] [IsAlgClosed C] [Field κ] [IsAlgClosed κ] [CharZero κ] (S : ValuationSubring C)
    (res : S →+* κ) {s : Sp S ⟶ B} {x : Sp C ⟶ B} {y : Sp κ ⟶ B} (hx : spMap S.subtype ≫ s = x)
    (hy : spMap res ≫ s = y)
    (I : TateIso D C (Over.mk x ⟶ P.A) (fun a g => g ≫ act a) (fun n g g' c => WeilIs P.A P.L n g g' (unitOn c))) :
    ∃ (I' : TateIso D κ (Over.mk y ⟶ P.A) (fun a g => g ≫ act a) (fun n g g' c => WeilIs P.A P.L n g g' (unitOn c)))
      (ev : ℕ → D.La → (Over.mk s ⟶ P.A)),
      (∀ n a, (Over.homMk (spMap S.subtype) hx : Over.mk x ⟶ Over.mk s) ≫ ev n a = I.ev n a) ∧
      (∀ n a, (Over.homMk (spMap res) hy : Over.mk y ⟶ Over.mk s) ≫ ev n a = I'.ev n a) ∧
      ∀ n, 0 < n → ∀ z : S, (z : C) = I.ζ n → (I'.ζ n : κ) = res z := by
  haveI := P.isAb.proper
  haveI : CharZero C := charZero_of_isPrimitiveRoot I.ζ_prim
  let jx : Over.mk x ⟶ Over.mk s := Over.homMk (spMap S.subtype) hx
  let jy : Over.mk y ⟶ Over.mk s := Over.homMk (spMap res) hy
  let e : (Over.mk s ⟶ P.A) ≃* (Over.mk x ⟶ P.A) := MulEquiv.ofBijective _ (preHom_bijective P.A S hx)
  have he : ∀ a, e a = jx ≫ a := fun _ => rfl
  let r : (Over.mk s ⟶ P.A) →* (Over.mk y ⟶ P.A) := preHom jy
  let F : (Over.mk x ⟶ P.A) →* (Over.mk y ⟶ P.A) := r.comp e.symm.toMonoidHom
  have hF : ∀ a, F (e a) = jy ≫ a := fun a => congrArg r (e.symm_apply_apply a)
  have hz : ∀ n : ℕ, ∃ u : Sˣ, 0 < n → Units.map S.subtype.toMonoidHom u = I.ζ n ∧
      IsPrimitiveRoot (Units.map res.toMonoidHom u) n := fun n => by
    by_cases hn : 0 < n
    · obtain ⟨u, hu⟩ := exists_root S res hn (I.ζ_prim n hn)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => absurd h hn⟩
  choose ζ hζ using hz
  have hi : Function.Injective (Units.map S.subtype.toMonoidHom) := Units.map_injective Subtype.val_injective
  have hw : ∀ (n : ℕ) a b (c : Sˣ), a ^ n = 1 → b ^ n = 1 →
      WeilIs P.A P.L n a b (unitOn (Units.map S.subtype.toMonoidHom c)) →
      WeilIs P.A P.L n (F a) (F b) (unitOn (Units.map res.toMonoidHom c)) := fun n a b c ha hb H => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨d, hd, -⟩ := (h₁.weil B P n (Over.mk s)).1 a b (e.injective (by rw [map_pow, ha, map_one]))
      (e.injective (by rw [map_pow, hb, map_one]))
    obtain ⟨u, rfl⟩ := unitOn_bijective.2 d
    have q := CommPairing.weilIs_pull h₁.globalFns P.isAb P.isLB jx hd
    have q' := CommPairing.weilIs_pull h₁.globalFns P.isAb P.isLB jy hd
    have e₁ := ((h₁.weil B P n (Over.mk x)).1 _ _ ha hb).unique q H
    obtain rfl : u = c := hi (unitOn_bijective.1 ((map_unitOn _ _).symm.trans e₁))
    rw [hF, hF, ← map_unitOn]
    exact q'
  have ht : ∀ n, 0 < n → ∀ a, I.ev n a ^ n = 1 := fun n hn a => (I.onto n hn _).2 ⟨a, rfl⟩
  have ht' : ∀ n, 0 < n → ∀ a, F (I.ev n a) ^ n = 1 := fun n hn a => by rw [← map_pow, ht n hn, map_one]
  have hiso : ∀ n : ℕ, 0 < n → ∀ a b, WeilIs P.A P.L n (F (I.ev n a)) (F (I.ev n b))
      (unitOn (Units.map res.toMonoidHom (ζ n) ^ D.EF a b)) := fun n hn a b => by
    rw [← map_zpow]
    refine hw n _ _ _ (ht n hn a) (ht n hn b) ?_
    rw [map_zpow, (hζ n hn).1]
    exact I.isom n hn a b
  have hker : ∀ n, 0 < n → ∀ a, F (I.ev n a) = 1 → ∃ b, a = n • b := fun n hn a ha =>
    exists_eq_smul_of_dvd D hn fun b => by
      have q := hiso n hn a b
      rw [ha] at q
      have q₂ := (h₁.weil B P n (Over.mk y)).2.1 _ _ _ _ _ q q
      rw [_root_.mul_one] at q₂
      have q₃ := ((h₁.weil B P n (Over.mk y)).1 _ _ (one_pow n) (ht' n hn b)).unique q₂ q
      have q₄ := mul_eq_left.1 q₃
      exact ((hζ n hn).2.zpow_eq_one_iff_dvd _).1 (unitOn_bijective.1 (q₄.trans (map_one _).symm))
  refine ⟨{ ζ := fun n => Units.map res.toMonoidHom (ζ n)
            ζ_prim := fun n hn => (hζ n hn).2
            ζ_pow := fun n m hn hm => ?_
            ev := fun n a => F (I.ev n a)
            add := fun n a b => by rw [I.add, map_mul]
            lin := fun n c a => ?_
            ker := fun n hn a => ⟨hker n hn a, fun h => by rw [(I.ker n hn a).2 h, map_one]⟩
            onto := fun n hn z => ⟨fun hz => ?_, fun ⟨a, ha⟩ => ha ▸ ht' n hn a⟩
            tower := fun n m hn hm a => by rw [← map_pow, I.tower n m hn hm]
            isom := hiso }, fun n a => e.symm (I.ev n a), fun n a => e.apply_symm_apply _, fun _ _ => rfl,
    fun n hn z hz => ?_⟩
  · rw [← map_pow]
    congr 1
    apply hi
    rw [map_pow, (hζ _ (Nat.mul_pos hn hm)).1, (hζ n hn).1, I.ζ_pow n m hn hm]
  · rw [I.lin]
    obtain ⟨g, hg⟩ := e.surjective (I.ev n a)
    rw [← hg, hF, he, Category.assoc, ← he, hF, Category.assoc]
  · have c₁ := (h₁.mulN B P n hn).2.2.2.2 C x (Nat.cast_ne_zero.2 hn.ne')
    have c₂ := (h₁.mulN B P n hn).2.2.2.2 κ y (Nat.cast_ne_zero.2 hn.ne')
    let f : {g : Over.mk x ⟶ P.A // g ^ n = 1} → {g : Over.mk y ⟶ P.A // g ^ n = 1} :=
      fun g => ⟨F g.1, by rw [← map_pow, g.2, map_one]⟩
    have hf : Function.Injective f := fun a b h => by
      have h' : F a.1 = F b.1 := congrArg Subtype.val h
      obtain ⟨c, hc⟩ := (I.onto n hn (a.1 / b.1)).1 (by rw [div_pow, a.2, b.2, div_one])
      have := (I.ker n hn c).2 (hker n hn c (by rw [hc, map_div, h', div_self']))
      exact Subtype.ext (div_eq_one.1 (hc.symm.trans this))
    haveI : Finite {g : Over.mk y ⟶ P.A // g ^ n = 1} := Nat.finite_of_card_ne_zero (by rw [c₂]; positivity)
    obtain ⟨g, hg⟩ := (hf.bijective_of_nat_card_le (by rw [c₁, c₂])).2 ⟨z, hz⟩
    obtain ⟨a, ha⟩ := (I.onto n hn g.1).1 g.2
    exact ⟨a, (congrArg F ha).trans (congrArg Subtype.val hg)⟩
  · have : z = ζ n := Subtype.ext (hz.trans (congrArg Units.val (hζ n hn).1).symm)
    rw [this]
    rfl
end GlobalTheory.Ex.Specialise
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.Ex.Specialise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
theorem exists_specialisation : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllD fun D => ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C], (∀ n : ℕ, 0 < n → ‖(n : C)‖ = 1) → ∀ (o : Full D C) (M : Mdl o), IsProper M.t.G.hom → ∀ (S : ValuationSubring C), (∀ x, x ∈ S ↔ ‖x‖ ≤ 1) → ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (res : S →+* κ), (∀ x : S, ‖(x : C)‖ < 1 → res x = 0) → ∀ (m : ℕ) (v : D.La → S), Odd m → 3 ≤ m → o.Theta m (fun x => v x) → (∃ x, res (v x) ≠ 0) → ∃ o' : Full D κ, (∀ r : S, (r : C) = o.ρ → o'.ρ = res r) ∧ (∀ n, 0 < n → ∀ z : S, (z : C) = o.I.ζ n → (o'.I.ζ n : κ) = res z) ∧ o'.Theta m fun x => res (v x) := by
  intro hV _ _ _ _ _ _ E _ _ _ H D C _ _ _ _ _ hn o M hp S hS κ _ _ res _ m v _ hm hth hv
  letI := H.starRing
  have h₁ : Laws := hV.1.1
  have h₂ : Laws2 := hV.1.2.1
  haveI : IsDiscreteValuationRing M.W := M.cdv.1
  have hu : ∀ n : ℕ, 0 < n → IsUnit (n : S) := fun n h => by
    have h₀ : (n : C) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    refine IsUnit.of_mul_eq_one ⟨(n : C)⁻¹, (hS _).2 (by rw [norm_inv, hn n h, inv_one])⟩ (Subtype.ext ?_)
    exact (congrArg (· * (n : C)⁻¹) (map_natCast S.subtype n)).trans (mul_inv_cancel₀ h₀)
  haveI : CharZero κ := charZero_of_inj_zero fun n h => by
    by_contra h₀
    have := (hu n (Nat.pos_of_ne_zero h₀)).map res
    rw [map_natCast] at this
    exact this.ne_zero h
  obtain ⟨T, φ, hφ, hL, ha⟩ := exists_pat h₁ h₂ o M hp
  let g : M.W →+* S := ((algebraMap (FractionRing M.W) C).comp (algebraMap M.W _)).codRestrict S
    fun w => (hS _).2 (M.ext.1 w)
  let s : Sp S ⟶ Sp M.W := spMap g
  have hs : spMap S.subtype ≫ s = jFK (R := M.W) C ≫ jK M.W := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hx : spMap S.subtype ≫ s = (baseOver (Sp C)).hom ≫ jFK (R := M.W) C ≫ jK M.W :=
    hs.trans (Category.id_comp _).symm
  have hy : spMap res ≫ s = (baseOver (Sp κ)).hom ≫ spMap res ≫ s := (Category.id_comp _).symm
  obtain ⟨T', n, -⟩ := CM.PAT.exists_pullback E H _ _ (spMap res ≫ s) T
  have hL' : LBIso T'.t.PP.L (T.t.PP.L.pull n.φ) := (CM.PAT.exists_of_sabMap E H _ _ _ T _ n).2.symm
  have b₁ := pushHom_bijective hφ (baseOver (Sp C))
  have b₂ := pushHom_bijective n.cart (baseOver (Sp κ))
  have onto : ∀ {Q Q' : Type} [Group Q] [Group Q'] {f : Q →* Q'}, Function.Bijective f → ∀ k, 0 < k → ∀ z : Q',
      z ^ k = 1 → ∃ y : Q, y ^ k = 1 ∧ f y = z := fun {Q Q'} _ _ {f} hf k _ z hz => by
    obtain ⟨y, rfl⟩ := hf.2 z
    exact ⟨y, hf.1 (by rw [map_pow, hz, map_one]), rfl⟩
  obtain ⟨I₁, e₁⟩ := TateIsoFieldExt.up D (RingHom.id C) (pushHom hφ (baseOver (Sp C)))
    (act' := fun a g => g ≫ T.t.act.act a) (e' := fun k g g' c => WeilIs T.t.G T.t.PP.L k g g' (unitOn c))
    b₁.1 (onto b₁) (fun c y => Over.OverMorphism.ext (by
      change (y.left ≫ (o.oa.act c).left) ≫ φ = (y.left ≫ φ) ≫ (T.t.act.act c).left
      rw [Category.assoc, ha, Category.assoc]))
    (fun k y y' c => (weilIs_grpPullback_of_comm _ _ _ _ _ φ _ _ T.t.PP.isLB o.P.isLB hφ hL _ k y y' _ _ _ rfl rfl).symm)
    o.I
  obtain ⟨I₂, ev, e₂, e₃, e₄⟩ := exists_tateIso h₁ T.pol (fun a => T.t.act.act a) S res hx hy I₁
  obtain ⟨I₃, e₅⟩ := TateIsoFieldExt.down D (RingHom.id κ) (pushHom n.cart (baseOver (Sp κ)))
    (act := fun a g => g ≫ T'.t.act.act a) (e := fun k g g' c => WeilIs T'.t.G T'.t.PP.L k g g' (unitOn c))
    b₂.1 (onto b₂) (fun c y => Over.OverMorphism.ext (by
      change (y.left ≫ (T'.t.act.act c).left) ≫ n.φ = (y.left ≫ n.φ) ≫ (T.t.act.act c).left
      rw [Category.assoc, n.act, Category.assoc]))
    (fun c => by haveI := T'.t.act.hom c; exact MonObj.one_comp _)
    (fun k y y' c =>
      (weilIs_grpPullback_of_comm _ _ _ _ _ n.φ _ _ T.t.PP.isLB T'.t.PP.isLB n.cart hL' _ k y y' _ _ _ rfl rfl).symm)
    I₂
  have hρ : o.ρ ∈ S := (hS _).2 (by
    have := congrArg norm o.ρ_sq
    rw [norm_pow, norm_neg, hn _ H.d_prime.pos] at this
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this).le)
  have hr : (⟨o.ρ, hρ⟩ : S) ^ 2 = -(H.d : S) := Subtype.val_injective (o.ρ_sq.trans
    ((map_neg S.subtype _).trans (congrArg Neg.neg (map_natCast S.subtype _))).symm)
  have d₁ : DetCond D T.t.act (spMap S.subtype ≫ s) o.ρ := fun τ => by
    have := o.det τ
    rw [LiePull.lieMult_pull _ _ _ _ _ _ φ T.t.act _ hφ ha, LiePull.lieMult_pull _ _ _ _ _ _ φ T.t.act _ hφ ha] at this
    rw [hx]
    exact this
  have d₂ := detCond_reduce T S res s ⟨o.ρ, hρ⟩ hr d₁
  have d₃ : DetCond D T'.t.act (𝟙 _) (res ⟨o.ρ, hρ⟩) := fun τ => by
    rw [LiePull.lieMult_pull _ _ _ _ _ _ n.φ T.t.act _ n.cart n.act,
      LiePull.lieMult_pull _ _ _ _ _ _ n.φ T.t.act _ n.cart n.act, Category.id_comp]
    exact d₂ τ
  let oa : T'.pol.OAct (𝓞 E) :=
    { T'.t.act.toRingAct with
      rosati := fun a _ => ⟨⊤, trivial, by
        obtain ⟨u, hu⟩ := GlobalTheory.NormRos.exists_gen_rosati T'.t.PP.isLB _ _ (T'.t.adj a)
        exact ⟨_, DVR.pullGen_isGen _ _ _ _ hu _⟩⟩ }
  have m₀ : 0 < m := by omega
  have m₂ : 0 < m ^ 2 := pow_pos m₀ 2
  refine ⟨⟨T'.pol, oa, T'.t.prim, res ⟨o.ρ, hρ⟩, by rw [← map_pow, hr, map_neg, map_natCast], d₃, I₃, ‹_›⟩,
    fun r h => congrArg res (Subtype.ext h.symm),
    fun k hk z hz => (e₅ k hk).1.symm.trans (e₄ k hk z (hz.trans (e₁ k hk).1.symm)), ?_⟩
  refine (ThetaPtUp.isThetaPt_iff (P₀ := T.pol) (P := T'.pol) (T := baseOver (Sp κ)) n.cart hL'
    (fun a => congrArg (fun q => q.left) ((e₃ _ a).trans ((e₅ _ m₂).2 a)))
    (fun a => (I₃.onto _ m₂ _).2 ⟨a, rfl⟩) _).2 ?_
  refine isThetaPt_reduce h₁ h₂ T.pol S res hx hy (by omega) (hu m m₀) (ev (m ^ 2)) (fun a => ?_) (fun z hz => ?_) v ?_ hv
  · haveI := T.ab.proper
    apply (preHom_bijective T.t.G S hx).1
    rw [map_pow, map_one]
    exact (congrArg (· ^ m ^ 2) (e₂ _ a)).trans ((I₁.onto _ m₂ _).2 ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := (I₂.onto m m₀ z).1 hz
    refine ⟨a, (congrArg (· ^ m) (e₃ _ a)).trans ?_⟩
    rw [pow_two]
    exact I₂.tower m m m₀ m₀ a
  · exact (ThetaPtUp.isThetaPt_iff (P₀ := T.pol) (P := o.P) (T := baseOver (Sp C)) hφ hL
      (fun a => congrArg (fun q => q.left) ((e₂ _ a).trans ((e₁ _ m₂).2 a)))
      (fun a => (o.I.onto _ m₂ _).2 ⟨a, rfl⟩) _).1 hth
end GlobalTheory.Ex.Specialise
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_specialisation_with_thetaPoint : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllD fun D => ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C], (∀ n : ℕ, 0 < n → ‖(n : C)‖ = 1) → ∀ (o : Full D C) (M : Mdl o), IsProper M.t.G.hom → ∀ (S : ValuationSubring C), (∀ x, x ∈ S ↔ ‖x‖ ≤ 1) → ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (res : S →+* κ), (∀ x : S, ‖(x : C)‖ < 1 → res x = 0) → ∀ (m : ℕ) (v : D.La → S), Odd m → 3 ≤ m → o.Theta m (fun x => v x) → (∃ x, res (v x) ≠ 0) → ∃ o' : Full D κ, (∀ r : S, (r : C) = o.ρ → o'.ρ = res r) ∧ (∀ n, 0 < n → ∀ z : S, (z : C) = o.I.ζ n → (o'.I.ζ n : κ) = res z) ∧ o'.Theta m fun x => res (v x) := by
  first | exact @GlobalTheory.Ex.Specialise.exists_specialisation | exact GlobalTheory.Ex.Specialise.exists_specialisation | (intros; apply GlobalTheory.Ex.Specialise.exists_specialisation <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.ThetaClosure
open GlobalTheory.ThetaCharts GlobalTheory.LevCover
theorem exists_trait : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (m : ℕ) (ρ z : K) (v : D.La → K), Odd m → Compat H (m ^ 2) z ρ → v ≠ 0 → (∀ G, VanishC D m G → MvPolynomial.eval₂ (cf z ρ) v G = 0) → ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (_ : CharZero C) (S : ValuationSubring C) (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (res : S →+* κ) (i : K →+* κ) (o : Full D C) (_ : Mdl o) (v' : D.La → S) (r' z' : S), (∀ n : ℕ, 0 < n → ‖(n : C)‖ = 1) ∧ (∀ x, x ∈ S ↔ ‖x‖ ≤ 1) ∧ (∀ x : S, ‖(x : C)‖ < 1 → res x = 0) ∧ o.Theta m (fun x => v' x) ∧ (∀ x, res (v' x) = i (v x)) ∧ (r' : C) = o.ρ ∧ res r' = i ρ ∧ (z' : C) = o.I.ζ (m ^ 2) ∧ res z' = i z := by
  intro hV h6 hU hX hT hE hA E _ _ _ H D l Xo c W₀ Y K _ _ _ m ρ z v hm hc hv hvan
  letI := H.starRing
  have hL : Laws := hV.1.1
  have hN : 0 < m ^ 2 := pow_pos hm.pos 2
  haveI := c.fin
  have hζ : IsPrimitiveRoot (zeta (m ^ 2)) (m ^ 2) := Complex.isPrimitiveRoot_exp _ hN.ne'
  let L : IntermediateField c.F ℂ := IntermediateField.adjoin c.F {zeta (m ^ 2)}
  haveI : FiniteDimensional c.F L := IntermediateField.adjoin.finiteDimensional (hζ.isIntegral hN).tower_top
  let ξ₀ : L := ⟨zeta (m ^ 2), IntermediateField.mem_adjoin_simple_self _ _⟩
  have hξ₀ : IsPrimitiveRoot ξ₀ (m ^ 2) := IsPrimitiveRoot.of_map_of_injective (f := L.val.toRingHom) hζ
    Subtype.val_injective
  let ξ : Lˣ := (hξ₀.isUnit hN.ne').unit
  have hξ : IsPrimitiveRoot ξ (m ^ 2) := IsPrimitiveRoot.coe_units_iff.1 hξ₀
  let r₀ : c.F := IntermediateField.inclusion c.le (baseKA l).ρ
  obtain ⟨hqc, hlft⟩ := finiteType_of_qproj Xo.qproj
  obtain ⟨Ix, _, A, _, x, gam, J, _, q, w, hq, hft, hs, hcov, hpt⟩ := exists_charts (L := L) hL hV.1.2.1 Y.oF
    (pullback.snd Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom)) hm hξ
  let χ₀ : MvPolynomial (Fin 2) ℤ →+* L := cf ξ₀ (algebraMap c.F L r₀)
  have hχ₀ : L.val.toRingHom.comp χ₀ = cf (zeta (m ^ 2)) H.rt0 := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) fun i => ?_
    fin_cases i
    · simp [χ₀, ξ₀]
    · simp [χ₀]; rfl
  have key : ∀ (G : MvPolynomial D.La (MvPolynomial (Fin 2) ℤ)) (d : ℕ), G.IsHomogeneous d →
      (∀ i, MvPolynomial.eval₂ ((gam i).comp χ₀) (fun a => w i (q a)) G = 0) →
      MvPolynomial.eval₂ (cf z ρ) v G = 0 := fun G d hG h0 => by
    refine hvan G ⟨hm, ⟨d, hG⟩, fun o hρ hz u hu => ?_⟩
    obtain ⟨I', hI'⟩ := GlobalTheory.TateRoot.exists_tateIso_zeta_eq E H D l ℂ _ _ _ o.I l.A (zeta l.A) l.A_pos
      (Complex.isPrimitiveRoot_exp _ l.A_pos.ne')
    obtain ⟨y, ⟨hy, φ, h1, h2, h3, -⟩, -⟩ := (GlobalTheory.T.fullTorsionObject_existsUnique_moduliPoint hV h6 hU hX hT hE hA E H D l Xo c W₀ Y ℂ c.F.val.toRingHom).1
      { o with I := I' } (fun r hr => hρ.trans hr.symm) (fun r hr => hI'.trans hr.symm)
    obtain ⟨i, f, hf, hth⟩ := hcov ℂ y o φ L.val.toRingHom ⟨h1, h2, h3⟩ hy hz
    obtain ⟨s, rfl⟩ := (theta_iff hL o hm hth).1 hu
    have e := congrArg f (h0 i)
    rw [MvPolynomial.eval₂_comp_left, ← RingHom.comp_assoc, hf, hχ₀, map_zero] at e
    rw [eval₂_smul _ hG]
    exact mul_eq_zero_of_right _ e
  let r := Function.surjInv hq
  have hr : ∀ j, q (r j) = j := Function.surjInv_eq hq
  have hvr : ∀ a, v (r (q a)) = v a := fun a => by
    have := key (MvPolynomial.X (r (q a)) - MvPolynomial.X a) 1
      ((MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_X _ _)) fun i => by simp [hr]
    simpa [sub_eq_zero] using this
  letI : ∀ i, Algebra ℚ (A i) := fun i => (((gam i).comp (algebraMap c.F L)).comp (algebraMap ℚ c.F)).toAlgebra
  haveI := Fintype.ofFinite J
  obtain ⟨i, W, _, _, _, _, f, s, w', hW, hs0, hf, hw⟩ := GlobalTheory.T.cone_closure_arc_of_integral_image_reduction_alt GlobalTheory.T.exists_complete_discreteValuationRing_of_mem_closure_cones_alt GlobalTheory.T.exists_field_of_isIntegral_image' _
    (cf (zeta (m ^ 2)) H.rt0) (fun p => by
      have h1 : IsIntegral ℤ H.rt0 := IsIntegral.of_pow two_pos (by
        rw [H.sqrt_neg_disc_sq]; exact (isIntegral_natCast H.d).neg)
      induction p using MvPolynomial.induction_on with
      | C a => simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := a)
      | add p p' hp hp' => rw [map_add]; exact hp.add hp'
      | mul_X p i hp =>
        rw [map_mul]
        refine hp.mul ?_
        fin_cases i
        · simpa using hζ.isIntegral hN
        · simpa using h1)
    K J Ix (cf z ρ) hc A
    (fun i => (hft i).comp (RingHom.finite_algebraMap.2 (inferInstance : Module.Finite ℚ c.F)).finiteType)
    (fun i => (gam i).comp χ₀) (fun i p hp => by
      have : χ₀ p = 0 := Subtype.val_injective ((RingHom.congr_fun hχ₀ p).trans hp)
      rw [RingHom.comp_apply, this, map_zero])
    w (fun j => v (r j)) (fun h => hv (funext fun a => (hvr a).symm.trans (congrFun h (q a))))
    (fun G d hG h0 => by
      have := key (MvPolynomial.rename r G) d hG.rename_isHomogeneous fun i => by
        rw [MvPolynomial.eval₂_rename]
        simpa only [Function.comp_def, hr] using h0 i
      rwa [MvPolynomial.eval₂_rename] at this)
  haveI : CharZero W := charZero_of_injective_algebraMap (algebraMap K W).injective
  have hcdv : CDV W := ⟨inferInstance, hW, inferInstance⟩
  obtain ⟨C, _, _, _, _, _, g, hg, hext⟩ := GlobalTheory.Ex.exists_complete_isAlgClosed_cExt W (FractionRing W)
  have hg' : ∀ t, g t = algebraMap (FractionRing W) C t := hg
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap (FractionRing W) C).injective
  obtain ⟨S, κ, _, _, res, j, hS, hres, hj⟩ := exists_residue hext
  letI : Algebra ℚ W := ((algebraMap K W).comp (algebraMap ℚ K)).toAlgebra
  obtain ⟨b, hb⟩ := exists_lift_of_finite (f.comp ((gam i).comp (algebraMap c.F L)))
  let bF : c.F →+* C := (g.comp f).comp ((gam i).comp (algebraMap c.F L))
  obtain ⟨o₁, ho₁⟩ := (GlobalTheory.T.fullTorsionObject_existsUnique_moduliPoint hV h6 hU hX hT hE hA E H D l Xo c W₀ Y C bF).2.1 (spMap g ≫ spMap f ≫ x i)
  obtain ⟨M, -⟩ := GlobalTheory.T.moduli_model_ultrametric_points hV h6 hU hX hT hE hA E H D l Xo c W₀ Y C W hcdv hext (FractionRing W) g hg
    (spMap f ≫ x i) (b.comp (c.V W₀).subtype) (by
      rw [Model.j, Category.assoc Y.jQ, pullback.condition, ← Category.assoc Y.jQ, Y.jQ_over, Category.assoc,
        ← Category.assoc (x i), hs, spMap_comp'', spMap_comp'', ← RingHom.comp_assoc, ← hb]
      refine Eq.trans ?_ (congrArg (spMap _ ≫ ·) (spMap_comp'' _ (algebraMap W (FractionRing W))).symm)
      rw [spMap_comp'']) o₁ ho₁
  rw [← Category.assoc, spMap_comp''] at ho₁
  obtain ⟨φ, h1, h2, h3, -⟩ := ho₁
  obtain ⟨hdet, -⟩ := Y.oF.geom C (𝟙 _ ≫ spMap (g.comp f) ≫ x i)
    (bF.comp (IntermediateField.inclusion c.le).toRingHom) (by
      rw [Category.id_comp, pullback.condition, Category.assoc, ← Category.assoc (x i), hs, spMap_comp'', spMap_comp''])
  let o₂ : Full D C :=
    { o₁ with
      ρ := bF r₀
      ρ_sq := by
        have := congrArg (bF.comp (IntermediateField.inclusion c.le).toRingHom) (baseKA l).ρ_sq
        rwa [map_pow, map_neg, map_natCast] at this
      det := fun τ => by
        have e := GlobalTheory.LiePull.lieMult_pull _ _ _ Y.oF.t.G o₁.P.A _ φ Y.oF.t.act (ofRingAct o₁.oa.toRingAct) h1 h3 C (𝟙 _) τ
        rw [e, e]
        exact hdet τ }
  obtain ⟨I', hI', hth⟩ := hpt i C (g.comp f) o₂ φ ⟨h1, h2, h3⟩
  have hjK : ∀ p, (j (algebraMap K W (cf z ρ p)) : C) = g (f (gam i (χ₀ p))) := fun p => by
    rw [hj, ← hg', ← hf]; rfl
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S, κ, inferInstance,
    inferInstance, res, (res.comp j).comp (algebraMap K W), { o₂ with I := I' },
    { M with }, fun a => j (w' (q a)), j (algebraMap K W ρ), j (algebraMap K W z), fun n hn => ?_, hS, hres, ?_,
    fun a => ?_, ?_, rfl, ?_, rfl⟩
  · have h1 := hext.1 (algebraMap K W n)
    have h2 := hext.1 (algebraMap K W (n : K)⁻¹)
    have e : algebraMap (FractionRing W) C (algebraMap W _ (algebraMap K W n)) *
        algebraMap (FractionRing W) C (algebraMap W _ (algebraMap K W (n : K)⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), map_one, map_one, map_one]
    have e' := congrArg norm e
    rw [norm_mul, norm_one] at e'
    rw [map_natCast, map_natCast, map_natCast] at e' h1
    nlinarith [norm_nonneg (n : C)]
  · refine (theta_iff hL _ hm hth).2 ⟨Units.mk0 (g s) ((map_ne_zero g).2 hs0), funext fun a => ?_⟩
    rw [hj, ← hg', (hw _).1, map_mul]
    rfl
  · have := hres (j (w' (q a) - algebraMap K W (v (r (q a))))) (by rw [hj]; exact hext.2 _ (hw _).2)
    rw [map_sub, map_sub, sub_eq_zero, hvr] at this
    exact this
  · have := hjK (MvPolynomial.X 1)
    simp only [χ₀, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at this
    exact this
  · have := hjK (MvPolynomial.X 0)
    simp only [χ₀, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at this
    exact this.trans hI'.symm
end GlobalTheory.ThetaClosure
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_trait_specialisation_of_mem_closure_thetaPoints : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (m : ℕ) (ρ z : K) (v : D.La → K), Odd m → Compat H (m ^ 2) z ρ → v ≠ 0 → (∀ G, VanishC D m G → MvPolynomial.eval₂ (cf z ρ) v G = 0) → ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (_ : CharZero C) (S : ValuationSubring C) (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (res : S →+* κ) (i : K →+* κ) (o : Full D C) (_ : Mdl o) (v' : D.La → S) (r' z' : S), (∀ n : ℕ, 0 < n → ‖(n : C)‖ = 1) ∧ (∀ x, x ∈ S ↔ ‖x‖ ≤ 1) ∧ (∀ x : S, ‖(x : C)‖ < 1 → res x = 0) ∧ o.Theta m (fun x => v' x) ∧ (∀ x, res (v' x) = i (v x)) ∧ (r' : C) = o.ρ ∧ res r' = i ρ ∧ (z' : C) = o.I.ζ (m ^ 2) ∧ res z' = i z := by
  first | exact @GlobalTheory.ThetaClosure.exists_trait | exact GlobalTheory.ThetaClosure.exists_trait | (intros; apply GlobalTheory.ThetaClosure.exists_trait <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.CosetGood
theorem subsingleton_lattice (hV : HV) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
    (o : Full D C) (M : Mdl o) {n j : ℕ} (hn : n.Prime) (ho : Odd n) (h1 : ‖(n : C)‖ = 1) (hj : 2 ≤ j) (v : D.La → C)
    (hv : o.Theta (n ^ j) v) (hle : ∀ x, ‖v x‖ ≤ 1) (hco : ∀ x, ∃ h, ‖v (x + n ^ (j - 1) • h)‖ = 1) :
    Subsingleton M.P.D.toPre.X := by
  letI := H.starRing
  have hL : Laws := hV.1.1
  have hL2 : Laws2 := hV.1.2.1
  obtain ⟨hdvr, hcomp, hchar⟩ := (GlobalTheory.LN.cDvr_iff M.W).1 M.cdv
  have hR : AdmBase M.W (IsLocalRing.maximalIdeal M.W) := ⟨inferInstance, inferInstance, inferInstance, hcomp⟩
  have hev := M.P.D.psi_even
  have hbi := M.P.D.tau_bimult
  obtain ⟨S, hS⟩ := exists_unitBall C
  obtain ⟨N, ν, hν⟩ := GlobalTheory.ValuesExist.exists_integral_values hL M.W M.P.D.toPre hev hbi C S
    fun r => (hS _).2 (M.ext.1 r)
  have hI : ν.IntN := ⟨S, hS, hν⟩
  obtain ⟨Q, hQ⟩ := GlobalTheory.T.degenerationValues_int_of_admissibleBase M.W _ hR M.P.D C M.ext N ν hI
  have hT := GlobalTheory.T.abelianPartValues_torsion_pairing_separation_integral hL hL2 (GlobalTheory.T.abelianPartValues_of_expansionLaws hL) M.W M.P.D.toPre hev hbi C
    ⟨M.ext.1, fun r hr => M.ext.2 r (bot_le (a := IsLocalRing.maximalIdeal M.W) hr)⟩ N ν hI n hn ho h1
  obtain ⟨g₁, g₂, g₃, -, g₅⟩ := GlobalTheory.T.torus_torsion_points_correspond_values M.W M.P.D.toPre hev hbi C N ν
  have hk : 0 < (n ^ j) ^ 2 := pow_pos (pow_pos hn.pos _) _
  obtain ⟨g₆, g₇, g₈⟩ := g₅ ((n ^ j) ^ 2)
  obtain ⟨f, f₁, f₂, f₃, f₄, -⟩ := GlobalTheory.T.uniformisation_torsion_identification_with_pairing hV.1 M.W _ hR M.P.D M.P.A M.t.G M.t.semi M.P.U C _ hk
  obtain ⟨e, he⟩ := exists_mulEquiv_of_isGrpPullback M.cart (𝟙 (Sp C)) (jFK (R := M.W) C) (Category.id_comp _).symm
  let x : D.La → (TFK (R := M.W) C ⟶ M.P.A.A) := fun a => e (o.I.ev ((n ^ j) ^ 2) a)
  have hp : ∀ a, o.I.ev ((n ^ j) ^ 2) a ^ (n ^ j) ^ 2 = 1 := fun a => (o.I.onto _ hk _).2 ⟨a, rfl⟩
  have hx : ∀ a, x a ^ (n ^ j) ^ 2 = 1 := fun a => (map_pow e _ _).symm.trans ((congrArg e (hp a)).trans (map_one e))
  have hv' : IsThetaPt M.P.A (n ^ j) x fun a => fnOf (v a) := by
    have key : ∀ (s : Sp C ⟶ (TK M.W).left) (_ : s = 𝟙 _ ≫ jFK (R := M.W) C) (y : D.La → (Over.mk s ⟶ M.P.A.A)),
        (∀ a, (y a).left = (o.I.ev ((n ^ j) ^ 2) a).left ≫ M.φ) → IsThetaPt M.P.A (n ^ j) y fun a => fnOf (v a) := by
      rintro s rfl y hy
      exact (ThetaPtUp.isThetaPt_iff (T := baseOver (Sp C)) M.cart M.lb hy hp _).1 hv
    exact key _ (Category.id_comp _).symm x fun a => he _
  have hm : ((n ^ j : ℕ) : C) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos hn.pos _).ne'
  obtain ⟨-, c₂, c₃, -⟩ := GlobalTheory.T.thetaCoordinates_exist_unique_separate_points hL C _ M.P.A (jFK (R := M.W) C) (n ^ j) ho.pow hm D.La x hx
  haveI := subsingleton_of_labels N Q hQ hn ho h1 hT hj (fun q a => ∃ p, ν.QPt p q ∧ f p = x a) (fun a => ?_)
    (fun q => ?_) ?_ ?_ v (fun q hq => ?_) hle hco
  · exact ν.eX.symm.toEquiv.subsingleton
  · obtain ⟨p, hp⟩ := f₂ _ (hx a)
    obtain ⟨q, hq, -⟩ := g₆ p
    exact ⟨q, p, hq, hp⟩
  · obtain ⟨p, hp⟩ := g₇ q
    obtain ⟨w, hw⟩ := M.P.U.toUnifPre.ext
    have h₀ : f p ^ (n ^ j) ^ 2 = 1 := ((f₁ p (f p)).2 rfl w hw).1
    obtain ⟨a, ha⟩ := (o.I.onto _ hk (e.symm (f p))).1
      ((map_pow e.symm _ _).symm.trans ((congrArg e.symm h₀).trans (map_one e.symm)))
    exact ⟨a, p, hp, ((congrArg e ha).trans (e.apply_symm_apply _)).symm⟩
  · rintro q q' a a' ⟨p, hp, e₁⟩ ⟨p', hp', e₂⟩
    obtain ⟨p'', hp''⟩ := g₇ (q * q')
    refine ⟨p'', hp'', (f₄ p p' p'' ⟨p'', ?_, (g₃ _ _ _ _ _ _ hp.2 hp'.2 hp''.2).2 rfl, qk_equiv_refl hbi _⟩).trans ?_⟩
    · rw [← hp''.1, ← hp.1, ← hp'.1, ← map_add]; rfl
    · rw [e₁, e₂]
      exact ((congrArg e (o.I.add _ a a')).trans (map_mul e _ _)).symm
  · rintro q q' a ⟨p, hp, e₁⟩ ⟨p', hp', e₂⟩
    exact (g₈ p p' q q' hp hp').1 ((f₃ p p').1 (e₁.trans e₂.symm))
  · choose p hp hp' using hq
    have ht := GlobalTheory.T.theta_constants_eq_degeneration_series hV GlobalTheory.T.torus_torsion_points_correspond_values (GlobalTheory.T.families_values_correspond hL hL2) M.W _ M.cdv rfl M.P.D M.P.A M.t.G M.t.semi M.P.U C M.ext
      N ν (n ^ j) ho.pow D.La p q x (fun a => (f₁ _ _).2 (hp' a).symm) hp
    obtain ⟨c, hc⟩ := (c₂ 1 _ v ((c₃ _).1 ht)).1 ((c₃ _).1 hv')
    exact ⟨c, fun a => congrFun hc a⟩
end GlobalTheory.CosetGood
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.CosetGood
theorem isProper_of_unit_in_cosets : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllD fun D => ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] (o : Full D C) (M : Mdl o) (n j : ℕ), n.Prime → Odd n → ‖(n : C)‖ = 1 → 2 ≤ j → ∀ v, o.Theta (n ^ j) v → (∀ x, ‖v x‖ ≤ 1) → (∀ x, ∃ h, ‖v (x + n ^ (j - 1) • h)‖ = 1) → IsProper M.t.G.hom := by
  intro hV _ _ _ _ _ _ E _ _ _ H D C _ _ _ _ _ o M n j hn ho h1 hj v hv hle hco
  obtain ⟨hdvr, hcomp, hchar⟩ := (GlobalTheory.LN.cDvr_iff M.W).1 M.cdv
  exact (isAbelianScheme_of_unif_of_subsingleton hV.1.1 hV.1.2.1 M.W hcomp M.P.D M.P.A M.t.G M.t.semi M.P.U
    (subsingleton_lattice hV o M hn ho h1 hj v hv hle hco)).proper
end GlobalTheory.CosetGood
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.isProper_of_theta_unit_in_every_coset : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllD fun D => ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] (o : Full D C) (M : Mdl o) (n j : ℕ), n.Prime → Odd n → ‖(n : C)‖ = 1 → 2 ≤ j → ∀ v, o.Theta (n ^ j) v → (∀ x, ‖v x‖ ≤ 1) → (∀ x, ∃ h, ‖v (x + n ^ (j - 1) • h)‖ = 1) → IsProper M.t.G.hom := by
  first | exact @GlobalTheory.CosetGood.isProper_of_unit_in_cosets | exact GlobalTheory.CosetGood.isProper_of_unit_in_cosets | (intros; apply GlobalTheory.CosetGood.isProper_of_unit_in_cosets <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex.ClosurePoint
theorem exists_full_of_closure_of_cosets :
    HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n j : ℕ) (ρ z : K) (v : D.La → K), n.Prime → Odd n → 2 ≤ j → Compat H ((n ^ j) ^ 2) z ρ → (∀ G, VanishC D (n ^ j) G → MvPolynomial.eval₂ (cf z ρ) v G = 0) → (∀ x, ∃ h, v (x + n ^ (j - 1) • h) ≠ 0) → ∃ o : Full D K, o.ρ = ρ ∧ (o.I.ζ ((n ^ j) ^ 2) : K) = z ∧ o.Theta (n ^ j) v := by
  intro h1 h2 h3 h4 h5 h6 h7 E _ _ _ H D l Xo c W₀ Y K _ _ _ n j ρ z v hn hodd hj hc hvan hcos
  have hm : Odd (n ^ j) := hodd.pow
  have hn3 : 3 ≤ n := by
    have := hn.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  have hm3 : 3 ≤ n ^ j := hn3.trans (Nat.le_self_pow (by omega) n)
  have hv0 : v ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := hcos 0
    exact hx (by rw [h]; rfl)
  obtain ⟨C, _, _, _, _, _, S, κ, _, _, res, i, o, M, v', r', z', hnorm, hS, hres, hth, hv', hr', hρ,
    hz', hz⟩ := GlobalTheory.T.exists_trait_specialisation_of_mem_closure_thetaPoints h1 h2 h3 h4 h5 h6 h7 E H D l Xo c W₀ Y K (n ^ j) ρ z v hm hc hv0 hvan
  have hunit : ∀ x, v x ≠ 0 → ‖(v' x : C)‖ = 1 := by
    intro x hx
    have hle : ‖(v' x : C)‖ ≤ 1 := (hS _).1 (v' x).2
    by_contra hne
    have h0 := hres (v' x) (lt_of_le_of_ne hle hne)
    rw [hv' x] at h0
    exact hx (i.injective (by rw [h0, map_zero]))
  have hprop : IsProper M.t.G.hom :=
    GlobalTheory.T.isProper_of_theta_unit_in_every_coset h1 h2 h3 h4 h5 h6 h7 E H D C o M n j hn hodd (hnorm n hn.pos) hj
      (fun x => v' x) hth (fun x => (hS _).1 (v' x).2)
      (fun x => (hcos x).imp fun h hh => hunit _ hh)
  obtain ⟨o', hρ', hζ', hth'⟩ := GlobalTheory.T.exists_specialisation_with_thetaPoint h1 h2 h3 h4 h5 h6 h7 E H D C hnorm o M hprop S hS κ res
    hres (n ^ j) v' hm hm3 hth (by
      obtain ⟨x, hx⟩ := hcos 0
      exact ⟨_, by rw [hv']; exact (map_ne_zero i).2 hx⟩)
  refine GlobalTheory.T.exists_fullObject_of_thetaPoint_in_algClosed_subfield h1 h2 h3 h4 h5 h6 h7 E H D l Xo c W₀ Y K κ i (n ^ j) ρ z v o' hm hc
    ((hρ' r' hr').trans hρ) ((hζ' _ (by positivity) z' hz').trans hz) ?_
  have : (fun x => res (v' x)) = fun x => i (v x) := funext hv'
  rwa [this] at hth'
end GlobalTheory.Ex.ClosurePoint
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mem_thetaPoints_of_closure_coset_condition : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n j : ℕ) (ρ z : K) (v : D.La → K), n.Prime → Odd n → 2 ≤ j → Compat H ((n ^ j) ^ 2) z ρ → (∀ G, VanishC D (n ^ j) G → MvPolynomial.eval₂ (cf z ρ) v G = 0) → (∀ x, ∃ h, v (x + n ^ (j - 1) • h) ≠ 0) → ∃ o : Full D K, o.ρ = ρ ∧ (o.I.ζ ((n ^ j) ^ 2) : K) = z ∧ o.Theta (n ^ j) v := by
  first | exact @GlobalTheory.Ex.ClosurePoint.exists_full_of_closure_of_cosets | exact GlobalTheory.Ex.ClosurePoint.exists_full_of_closure_of_cosets | (intros; apply GlobalTheory.Ex.ClosurePoint.exists_full_of_closure_of_cosets <;> assumption)
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex.OneLevel
theorem exists_full_theta : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (FractionRing O') K] [Algebra (PowerSeries O') K] [FaithfulSMul (PowerSeries O') K] [Algebra.IsAlgebraic (PowerSeries O') K], (∀ x, algebraMap (FractionRing O') K (algebraMap O' _ x) = algebraMap (PowerSeries O') K (PowerSeries.C x)) → ∀ (S : Ser a K (algebraMap _ K)) (n j : ℕ), n.Prime → Odd n → IsUnit (n : O') → ¬ n ∣ H.d → 2 ≤ j → ∃ o : Full D K, o.ρ = S.A.ρ ∧ o.I.ζ ((n ^ j) ^ 2) = S.A.I.ζ ((n ^ j) ^ 2) ∧ o.Theta (n ^ j) (S.v (n ^ j)) := by
  intro h1 h2 h3 h4 h5 h6 h7 E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ a hb K _ _ _ _ _ _ _ S n j hn ho hu hd hj
  haveI : CharZero K := S.A.arc.charZero
  have hm : Odd (n ^ j) := ho.pow
  have hm2 : 0 < (n ^ j) ^ 2 := pow_pos hm.pos 2
  have hdN : ¬ H.d ∣ (n ^ j) ^ 2 := fun h => hd (by
    rw [(Nat.prime_dvd_prime_iff_eq H.d_prime hn).1 (H.d_prime.dvd_of_dvd_pow (H.d_prime.dvd_of_dvd_pow h))])
  obtain ⟨o, e1, e2, e3⟩ := GlobalTheory.T.mem_thetaPoints_of_closure_coset_condition h1 h2 h3 h4 h5 h6 h7 E H D l Xo c W₀ Y K n j S.A.ρ
    (S.A.I.ζ ((n ^ j) ^ 2)) (S.v (n ^ j)) hn ho hj
    (compat_of_not_dvd H hm2 hdN (IsPrimitiveRoot.coe_units_iff.2 (S.A.I.ζ_prim _ hm2)) S.A.ρ_sq)
    (fun G hG => by_contra fun hne => S.base.not_allC_false fun C _ _ _ _ _ gam u c1 c2 c3 c4 => hne (by
      obtain ⟨A', r', i1, ⟨_, o1, o2, -⟩, i3, i4⟩ := S.val C gam u c1 c2 c3 c4
      haveI : CharZero C := A'.arc.charZero
      have hr : r' ((n ^ j) ^ 2) ^ (n ^ j) ^ 2 = u := Units.ext (by
        rw [Units.val_pow_eq_pow_val, i3, ← map_pow, ← Units.val_pow_eq_pow_val, S.roots.pow hm2, S.r_one, c3]; rfl)
      have hr1 : ‖(r' ((n ^ j) ^ 2) : C)‖ < 1 := by
        rw [← hr, Units.val_pow_eq_pow_val, norm_pow] at c4
        exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hm2.ne').1 c4
      choose p hp using fun x => (existsUnique_twRel A'.be u _ hr (A'.q _ x)).exists
      obtain ⟨⟨s, hs⟩, -⟩ := i4 _ hm p hp
      have hbal : A'.arc.Bal (scaleForm A'.be _ hm2) := fun x y z => by
        refine congrArg ((((n ^ j) ^ 2 : ℕ) : ℤ) * ·) ((A'.be_eq _ _).trans (Eq.trans ?_ (A'.be_eq _ _).symm))
        refine (congrArg (a.be · _) (A'.ν.eX.apply_symm_apply _)).trans ((a.be_adj _ _ _).trans ?_)
        exact congrArg (a.be _ ·) (A'.ν.eX.apply_symm_apply _).symm
      have k1 := GlobalTheory.T.theta_series_identity_principle_complex_points h1 h2 h3 h4 h5 h6 h7 E H D O' C A'.arc _ (scaleForm A'.be _ hm2) hbal _ dvd_rfl hm
        (compat_of_not_dvd H hm2 hdN (IsPrimitiveRoot.coe_units_iff.2 (A'.I.ζ_prim _ hm2)) A'.ρ_sq) G hG
      have hC : CExt O' ⊥ C := ⟨fun x => by rw [c1]; exact c2 _, fun x hx => by
        rw [(Submodule.mem_bot _).1 hx, map_zero, map_zero, norm_zero]; exact one_pos⟩
      have k2 := GlobalTheory.eval_twist_tx_eq_zero_of_aeval_arcTx C A'.N _ (scaleForm A'.be _ hm2) _ dvd_rfl hm D.La (A'.q _)
        (fun x => (GlobalTheory.Ex.UnitNorm.norms_of_arc_input E H D l Xo c W₀ Y O' b ϖ a hb C hC A' i1).2.1 _ hm _) _ k1 _ hr1
      obtain ⟨d, hGd⟩ := hG.2.1
      apply gam.injective
      have ec : gam.comp (cf (S.A.I.ζ ((n ^ j) ^ 2) : K) S.A.ρ) = cf (A'.I.ζ ((n ^ j) ^ 2) : C) A'.ρ := by
        refine MvPolynomial.ringHom_ext (fun x => by simp) fun i => ?_
        fin_cases i
        · simpa [Lift.arc] using o2 _ hm2
        · simpa [Lift.arc] using o1
      rw [map_zero, MvPolynomial.eval₂_comp_left, ec, MvPolynomial.eval₂_eq_eval_map]
      have ev : gam ∘ S.v (n ^ j) = fun x => (s : C) * (A'.N.twist (scaleForm A'.be _ hm2) (r' ((n ^ j) ^ 2))).tx (n ^ j)
          (A'.N.twQ (scaleForm A'.be _ hm2) (r' ((n ^ j) ^ 2)) dvd_rfl (A'.q _ x)) := funext fun x =>
        (hs x).trans (congrArg _ (tx_scale A'.be _ hm2 u _ hr _ _ (hp x)))
      rw [ev, eval_mul_of_isHomogeneous (hGd.map _)]
      exact mul_eq_zero_of_right _ k2))
    (fun x => by
      have hX : algebraMap (PowerSeries O') K PowerSeries.X ≠ 0 := by rw [← S.r_one]; exact Units.ne_zero _
      obtain ⟨h, hh⟩ := (S.int n j hn ho hu (by omega) ⊤ fun _ => trivial).2.2
        ((ValuationSubring.valuation_eq_one_iff (⊤ : ValuationSubring K) ⟨_, trivial⟩).1
          (IsUnit.of_mul_eq_one ⟨_⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ hX)))) x
      exact ⟨h, fun e => by rw [e, map_zero] at hh; exact zero_ne_one hh⟩)
  exact ⟨o, e1, Units.ext e2, e3⟩
end GlobalTheory.Ex.OneLevel
end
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
set_option maxHeartbeats 1000000
theorem solution : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (FractionRing O') K] [Algebra (PowerSeries O') K] [FaithfulSMul (PowerSeries O') K] [Algebra.IsAlgebraic (PowerSeries O') K], (∀ x, algebraMap (FractionRing O') K (algebraMap O' _ x) = algebraMap (PowerSeries O') K (PowerSeries.C x)) → ∀ (S : Ser a K (algebraMap _ K)) (n j : ℕ), n.Prime → Odd n → IsUnit (n : O') → ¬ n ∣ H.d → 2 ≤ j → ∃ o : Full D K, o.ρ = S.A.ρ ∧ o.I.ζ ((n ^ j) ^ 2) = S.A.I.ζ ((n ^ j) ^ 2) ∧ o.Theta (n ^ j) (S.v (n ^ j)) := by
  first | exact @GlobalTheory.Ex.OneLevel.exists_full_theta | exact GlobalTheory.Ex.OneLevel.exists_full_theta | (intros; apply GlobalTheory.Ex.OneLevel.exists_full_theta <;> assumption)
