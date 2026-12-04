-- Prove2me | solution 1 for UpperTheory.Gal.productCup_of_system.tanConj_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:44.924566+00:00
-- url     : https://prove2.me/submissions/47defde9-801a-499e-a1fb-2c0909a4f290

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_a5.hex_be.Def_Development_AutomorphicArithmetic_KaehlerVanishing_DerivationEqOfFormallyEtaleOfEvaluationEq
import Definitions.hex_26.hex_7f.Def_Development_AutomorphicArithmetic_KaehlerVanishing_KaehlerFunctionalVanishingOfLocalizationAtPrime
import Definitions.hex_36.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TanConjEt
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_92.hex_13.Thm_UpperTheory_derivation_eq_of_formallyEtale_of_evaluation_eq
import Theorems.hex_09.hex_3b.Thm_UpperTheory_kaehler_functional_vanishing_of_localization_at_prime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
namespace UpperTheory.Gal.productCup_of_system
private theorem exists_stalk {Y : Scheme.{0}} (s' : Y ⟶ Sp ℂ) (y : CxPts s' (RingHom.id ℂ)) :
    ∃ (_ : Algebra ℂ (Y.presheaf.stalk (y.1 (IsLocalRing.closedPoint ℂ))))
      (ev : (Y.presheaf.stalk (y.1 (IsLocalRing.closedPoint ℂ))) →ₐ[ℂ] ℂ),
      (∀ (W : Y.Opens) (h : y.1 (IsLocalRing.closedPoint ℂ) ∈ W) (c : ℂ),
        (Y.presheaf.germ W _ h).hom (algebraMap ℂ (Sec s' W) c) = algebraMap ℂ _ c) ∧
      (∀ (W : Y.Opens) (h : y.1 (IsLocalRing.closedPoint ℂ) ∈ W) (b : Γ(Y, W)),
        ev ((Y.presheaf.germ W _ h).hom b) = CxPts.ev s' (RingHom.id ℂ) W b y) := by
  have bridge : ∀ (W : Y.Opens) (hW : y.1 (IsLocalRing.closedPoint ℂ) ∈ W) (b : Γ(Y, W)),
      (Scheme.stalkClosedPointTo y.1).hom ((Y.presheaf.germ W _ hW).hom b) = valR y.1 W b := by
    intro W hW b
    have hh : ⊤ ≤ y.1 ⁻¹ᵁ W := (Points.le_preimage_iff y.1 W).mpr hW
    rw [valR, dif_pos hh]
    have := congrArg (fun g => g.hom b) (Scheme.germ_stalkClosedPointTo y.1 W hW)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    rw [this]
    simp [Scheme.Hom.appLE]
    rfl
  have glue : ∀ (W : Y.Opens) (hW : y.1 (IsLocalRing.closedPoint ℂ) ∈ W) (c : ℂ),
      (Y.presheaf.germ W _ hW).hom (algebraMap ℂ (Sec s' W) c) =
        (Y.presheaf.germ ⊤ _ trivial).hom ((secMap s' ⊤).hom c) := by
    intro W hW c
    show (Y.presheaf.germ W _ hW).hom ((s'.appLE ⊤ W _).hom _) =
      (Y.presheaf.germ ⊤ _ trivial).hom ((s'.appLE ⊤ ⊤ _).hom _)
    rw [← Scheme.Hom.appLE_map (i := (homOfLE le_top).op), CommRingCat.comp_apply,
      TopCat.Presheaf.germ_res_apply]
    exact le_top
  letI alg : Algebra ℂ (Y.presheaf.stalk (y.1 (IsLocalRing.closedPoint ℂ))) :=
    ((Y.presheaf.germ ⊤ _ trivial).hom.comp (secMap s' ⊤).hom).toAlgebra
  have hev : ∀ c : ℂ, (Scheme.stalkClosedPointTo y.1).hom (algebraMap ℂ _ c) = c := by
    intro c
    have htop : ⊤ ≤ y.1 ⁻¹ᵁ (⊤ : Y.Opens) := Points.le_preimage_top y.1
    exact (bridge ⊤ trivial _).trans (Points.valR_constFn_of_over s' (RingHom.id ℂ) y.1 y.2 ⊤ htop c)
  refine ⟨alg, { toRingHom := (Scheme.stalkClosedPointTo y.1).hom, commutes' := hev }, ?_, ?_⟩
  · intro W hW c
    exact glue W hW c
  · intro W hW b
    exact bridge W hW b
end UpperTheory.Gal.productCup_of_system
namespace UpperTheory.Gal.productCup_of_system
private theorem mem_max_iff {S : Type} [CommRing S] [IsLocalRing S] [Algebra ℂ S] (ev : S →ₐ[ℂ] ℂ) (a : S) :
    a ∈ IsLocalRing.maximalIdeal S ↔ ev a = 0 := by
  have hs : Function.Surjective ev := fun c => ⟨algebraMap ℂ S c, by simp⟩
  rw [← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ev hs), RingHom.mem_ker]
private theorem exists_der {Y : Scheme.{0}} (s' : Y ⟶ Sp ℂ) (y0 : Y)
    [Algebra ℂ (Y.presheaf.stalk y0)] (ev : (Y.presheaf.stalk y0) →ₐ[ℂ] ℂ)
    (V : Y.Opens) (hV : IsAffineOpen V) (h : y0 ∈ V)
    (halg : ∀ c : ℂ, (Y.presheaf.germ V y0 h).hom (algebraMap ℂ (Sec s' V) c) = algebraMap ℂ _ c)
    (d : ℕ) (φ : Ω[Sec s' V⁄ℂ] →ₗ[ℂ] (Fin d → ℂ)) (e : Sec s' V → ℂ)
    (he : ∀ b : Sec s' V, e b = ev ((Y.presheaf.germ V y0 h).hom b))
    (hs : ∀ (b : Sec s' V) (ω : Ω[Sec s' V⁄ℂ]), φ (b • ω) = e b • φ ω)
    (hk : ∀ ω : Ω[Sec s' V⁄ℂ], φ ω = 0 → ∃ (m : ℕ) (b : Fin m → Sec s' V) (ω' : Fin m → Ω[Sec s' V⁄ℂ]),
      (∀ i, e (b i) = 0) ∧ ω = ∑ i, b i • ω' i) :
    ∃ δ : (Y.presheaf.stalk y0) →ₗ[ℂ] (Fin d → ℂ),
      (∀ a b, δ (a * b) = ev a • δ b + ev b • δ a) ∧
      (∀ b : Sec s' V, δ ((Y.presheaf.germ V y0 h).hom b) = φ (KaehlerDifferential.D ℂ (Sec s' V) b)) ∧
      ∀ η : (Y.presheaf.stalk y0) →ₗ[ℂ] ℂ, (∀ a b, η (a * b) = ev a * η b + ev b * η a) →
        ∃ r : (Fin d → ℂ) →ₗ[ℂ] ℂ, ∀ a, η a = r (δ a) := by
  letI : Algebra (Sec s' V) (Y.presheaf.stalk y0) := (Y.presheaf.germ V y0 h).hom.toAlgebra
  haveI : IsScalarTower ℂ (Sec s' V) (Y.presheaf.stalk y0) :=
    IsScalarTower.of_algebraMap_eq (fun c => (halg c).symm)
  let p : Ideal (Sec s' V) := (hV.primeIdealOf ⟨y0, h⟩).asIdeal
  haveI : p.IsPrime := (hV.primeIdealOf ⟨y0, h⟩).isPrime
  haveI : IsLocalization.AtPrime (Y.presheaf.stalk y0) p := hV.isLocalization_stalk ⟨y0, h⟩
  have hp : ∀ b : Sec s' V, b ∈ p ↔ ev (algebraMap (Sec s' V) _ b) = 0 := by
    intro b
    rw [← mem_max_iff ev, ← IsLocalization.AtPrime.comap_maximalIdeal (Y.presheaf.stalk y0) p]
    rfl
  obtain ⟨δ, h1, h2, h3⟩ := UpperTheory.kaehler_functional_vanishing_of_localization_at_prime (B := Sec s' V) (S := Y.presheaf.stalk y0) p ev hp d φ
    (fun b ω => (hs b ω).trans (by rw [he]; rfl))
    (fun ω hω => by
      obtain ⟨m, b, ω', hb, hω⟩ := hk ω hω
      exact ⟨m, b, ω', fun i => (he (b i)).symm.trans (hb i), hω⟩)
  exact ⟨δ, h1, h2, h3⟩
private theorem pb_res {Z Y : Scheme.{0}} (c : Y ⟶ Z) {U U0 : Z.Opens} (e0 : U0 ≤ U) {W : Y.Opens}
    (e : W ≤ c ⁻¹ᵁ U) (y0 : Y) (hW : y0 ∈ W) (h : y0 ∈ c ⁻¹ᵁ U0) (f : Γ(Z, U)) :
    pb c U0 y0 h ((Z.presheaf.map (homOfLE e0).op).hom f) =
      (Y.presheaf.germ W y0 hW).hom ((c.appLE U W e).hom f) := by
  simp [pb, Scheme.Hom.appLE, TopCat.Presheaf.germ_res_apply]
private theorem pb_const {Z Y : Scheme.{0}} {s : Z ⟶ Sp ℂ} {s' : Y ⟶ Sp ℂ} (c : Y ⟶ Z) (hc : c ≫ s = s')
    (U : Z.Opens) (y0 : Y) (h : y0 ∈ c ⁻¹ᵁ U) [Algebra ℂ (Y.presheaf.stalk y0)]
    (halg : ∀ (W : Y.Opens) (h : y0 ∈ W) (r : ℂ),
      (Y.presheaf.germ W y0 h).hom (algebraMap ℂ (Sec s' W) r) = algebraMap ℂ _ r) (r : ℂ) :
    pb c U y0 h (algebraMap ℂ (Sec s U) r) = algebraMap ℂ _ r := by
  have key := semiHom_appSec hc U
  unfold SemiHom at key
  have e1 : appSec s s' c U (algebraMap ℂ (Sec s U) r) = algebraMap ℂ (Sec s' (c ⁻¹ᵁ U)) r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, key r 1, map_one]
    rfl
  rw [← halg _ h r, ← e1]
  rfl
private theorem pb_etale {Z Y : Scheme.{0}} (c : Y ⟶ Z) (hc : Etale c) (U : Z.Opens) (hU : IsAffineOpen U)
    (y0 : Y) (h : y0 ∈ c ⁻¹ᵁ U) : (pb c U y0 h).FormallyEtale := by
  obtain ⟨V, hVa, hV, e⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens h
  have eq : pb c U y0 h = (Y.presheaf.germ V y0 hV).hom.comp (c.appLE U V e).hom := by
    ext f
    simp [pb, Scheme.Hom.appLE, TopCat.Presheaf.germ_res_apply]
  rw [eq]
  apply RingHom.FormallyEtale.comp
  · have := HasRingHomProperty.appLE @Etale c hc ⟨U, hU⟩ ⟨V, hVa⟩ e
    exact this.formallyEtale
  · letI := (Y.presheaf.germ V y0 hV).hom.toAlgebra
    haveI := (show IsAffineOpen V from hVa).isLocalization_stalk ⟨y0, hV⟩
    exact Algebra.FormallyEtale.of_isLocalization ((show IsAffineOpen V from hVa).primeIdealOf ⟨y0, hV⟩).asIdeal.primeCompl
end UpperTheory.Gal.productCup_of_system
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
namespace UpperTheory.Gal.productCup_of_system
theorem _root_.solution :
    ∀ (Z Y : Scheme.{0}) (s : Z ⟶ Sp ℂ) (s' : Y ⟶ Sp ℂ) (d : ℕ) (c1 c2 : Y ⟶ Z) (h1 : c1 ≫ s = s') (h2 : c2 ≫ s = s') (y : CxPts s' (RingHom.id ℂ)), Etale c1 → y.1 ≫ c1 = y.1 ≫ c2 → ∀ A A' : Matrix (Fin d) (Fin d) ℂ, IsTan d c1 c2 h1 h2 y A → IsTan d c1 c2 h1 h2 y A' → ∃ P : Matrix (Fin d) (Fin d) ℂ, IsUnit P.det ∧ A' = P * A * P⁻¹ := by
  intro Z Y s s' d c1 c2 h1 h2 y hc hcc A A' hA hA'
  obtain ⟨inst, ev, halg, hev⟩ := exists_stalk s' y
  obtain ⟨U, V, hV1, hV2, t, hyV, hU, hV, φ, hφs, hφ1, hφ2, hφk⟩ := hA
  obtain ⟨U', V', hV1', hV2', t', hyV', hU', hV', φ', hφs', hφ1', hφ2', hφk'⟩ := hA'
  have hy0V : y.1 (IsLocalRing.closedPoint ℂ) ∈ V := CxPts.mem_ptsIn.mp hyV
  have hy0V' : y.1 (IsLocalRing.closedPoint ℂ) ∈ V' := CxPts.mem_ptsIn.mp hyV'
  have hmU : c1 (y.1 (IsLocalRing.closedPoint ℂ)) ∈ U ⊓ U' := ⟨hV1 hy0V, hV1' hy0V'⟩
  obtain ⟨U0, hU0a, hmem, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens hmU
  have h1' : y.1 (IsLocalRing.closedPoint ℂ) ∈ c1 ⁻¹ᵁ U0 := hmem
  have hpt : c2 (y.1 (IsLocalRing.closedPoint ℂ)) = c1 (y.1 (IsLocalRing.closedPoint ℂ)) := by
    have := congrArg (fun g : Sp ℂ ⟶ Z => g (IsLocalRing.closedPoint ℂ)) hcc
    exact this.symm
  have h2' : y.1 (IsLocalRing.closedPoint ℂ) ∈ c2 ⁻¹ᵁ U0 := by
    show c2 (y.1 (IsLocalRing.closedPoint ℂ)) ∈ U0
    rw [hpt]
    exact hmem
  letI : Algebra (Sec s U0) (Y.presheaf.stalk (y.1 (IsLocalRing.closedPoint ℂ))) :=
    (pb c1 U0 _ h1').toAlgebra
  haveI : Algebra.FormallyEtale (Sec s U0) (Y.presheaf.stalk (y.1 (IsLocalRing.closedPoint ℂ))) :=
    pb_etale c1 hc U0 hU0a _ h1'
  haveI : IsScalarTower ℂ (Sec s U0) (Y.presheaf.stalk (y.1 (IsLocalRing.closedPoint ℂ))) :=
    IsScalarTower.of_algebraMap_eq (fun r => (pb_const c1 h1 U0 _ h1' halg r).symm)
  let a2 : Sec s U0 →ₐ[ℂ] Y.presheaf.stalk (y.1 (IsLocalRing.closedPoint ℂ)) :=
    { toRingHom := pb c2 U0 _ h2', commutes' := pb_const c2 h2 U0 _ h2' halg }
  have hval : ∀ f : Sec s U0, ev (algebraMap (Sec s U0) _ f) = ev (a2 f) := by
    intro f
    have e1 : ev (pb c1 U0 _ h1' f) = valR (y.1 ≫ c1) U0 f :=
      (hev _ h1' _).trans (Points.valR_comp y.1 c1 U0 f).symm
    have e2 : ev (pb c2 U0 _ h2' f) = valR (y.1 ≫ c2) U0 f :=
      (hev _ h2' _).trans (Points.valR_comp y.1 c2 U0 f).symm
    show ev (pb c1 U0 _ h1' f) = ev (pb c2 U0 _ h2' f)
    rw [e1, e2, hcc]
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ := exists_der s' _ ev V hV hy0V (halg V hy0V) d φ
    (fun b => CxPts.ev s' (RingHom.id ℂ) V b y) (fun b => (hev V hy0V b).symm) hφs hφk
  obtain ⟨δ', hδ1', hδ2', hδ3'⟩ := exists_der s' _ ev V' hV' hy0V' (halg V' hy0V') d φ'
    (fun b => CxPts.ev s' (RingHom.id ℂ) V' b y) (fun b => (hev V' hy0V' b).symm) hφs' hφk'
  have e0 : U0 ≤ U := hle.trans inf_le_left
  have e0' : U0 ≤ U' := hle.trans inf_le_right
  let τ : Fin d → Sec s U0 := fun l => (Z.presheaf.map (homOfLE e0).op).hom (t l)
  let τ' : Fin d → Sec s U0 := fun l => (Z.presheaf.map (homOfLE e0').op).hom (t' l)
  refine UpperTheory.derivation_eq_of_formallyEtale_of_evaluation_eq (A := Sec s U0) a2 ev hval d δ δ' hδ1 hδ1' hδ3 hδ3' τ τ' A A' ?_ ?_ ?_ ?_
  · intro l
    show δ (pb c1 U0 _ h1' (τ l)) = _
    rw [show pb c1 U0 _ h1' (τ l) = _ from pb_res c1 e0 hV1 _ hy0V h1' (t l)]
    exact (hδ2 _).trans (hφ1 l)
  · intro j
    show δ (pb c2 U0 _ h2' (τ j)) = _
    rw [show pb c2 U0 _ h2' (τ j) = _ from pb_res c2 e0 hV2 _ hy0V h2' (t j)]
    exact (hδ2 _).trans (hφ2 j)
  · intro l
    show δ' (pb c1 U0 _ h1' (τ' l)) = _
    rw [show pb c1 U0 _ h1' (τ' l) = _ from pb_res c1 e0' hV1' _ hy0V' h1' (t' l)]
    exact (hδ2' _).trans (hφ1' l)
  · intro j
    show δ' (pb c2 U0 _ h2' (τ' j)) = _
    rw [show pb c2 U0 _ h2' (τ' j) = _ from pb_res c2 e0' hV2' _ hy0V' h2' (t' j)]
    exact (hδ2' _).trans (hφ2' j)
end UpperTheory.Gal.productCup_of_system
