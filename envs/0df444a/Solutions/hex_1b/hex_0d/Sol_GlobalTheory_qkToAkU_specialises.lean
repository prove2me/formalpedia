-- Prove2me | solution 1 for GlobalTheory.qkToAkU_specialises
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:04:28.801429+00:00
-- url     : https://prove2.me/submissions/ab61e825-0819-4409-a6ac-08e77aaa9720

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PowEqOneOfInjective
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_57.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecExpandsAtOfIntegralFamily
import Definitions.hex_2c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PhiSpecialises
import Definitions.hex_2b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaOfPowEqOne
import Definitions.hex_31.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntegralFamiliesSpanGenerateValuationRingsStatement
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUSpecialises
import Theorems.hex_7f.hex_fd.Thm_GlobalTheory_ThetaSpecialise_exists_families
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_BoxExpansion_exists_ratio
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_1a.hex_96.Thm_GlobalTheory_ProdTorsion_exists_phiRel_smul
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_SecPull_existsUnique_secPull
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_ThetaAct_exists_ratio
import Theorems.hex_47.hex_a3.Thm_GlobalTheory_ThetaBaseChange_exists_unpull
import Theorems.hex_90.hex_bf.Thm_GlobalTheory_ThetaBaseChange_grp_generic
import Theorems.hex_23.hex_48.Thm_GlobalTheory_ThetaBaseChange_pow_eq_one_of_push
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_44.hex_8e.Thm_GlobalTheory_ThetaSpecialise_PSec_cancel
import Theorems.hex_0d.hex_9a.Thm_GlobalTheory_ThetaSpecialise_eq_zero_of_phiVal
import Theorems.hex_9c.hex_58.Thm_GlobalTheory_ThetaSpecialise_exists_actMap
import Theorems.hex_05.hex_61.Thm_GlobalTheory_ThetaSpecialise_exists_act_ratio
import Theorems.hex_37.hex_a7.Thm_GlobalTheory_ThetaSpecialise_exists_ratio
import Theorems.hex_0c.hex_1e.Thm_GlobalTheory_ThetaSpecialise_exists_side_map
import Theorems.hex_76.hex_8c.Thm_GlobalTheory_ThetaSpecialise_expandsF_of_integral
import Theorems.hex_8e.hex_4b.Thm_GlobalTheory_ThetaSpecialise_isPull_pullOver
import Theorems.hex_d7.hex_88.Thm_GlobalTheory_ThetaSpecialise_pow_eq_one_of_injective
import Theorems.hex_ef.hex_21.Thm_GlobalTheory_TorsionImage_exists_smul_of_phiVal
import Theorems.hex_79.hex_51.Thm_GlobalTheory_TorsionThetaLocal_exists_theta_of_pow_eq_one
import Theorems.hex_80.hex_5f.Thm_GlobalTheory_exists_linearEquiv_expandsF
import Theorems.hex_04.hex_f9.Thm_GlobalTheory_exists_sec_expandsAt_of_integral_family
import Theorems.hex_2b.hex_41.Thm_GlobalTheory_expandsAt_transport
import Theorems.hex_8d.hex_e8.Thm_GlobalTheory_isPullUnif_iff_stalks
import Theorems.hex_04.hex_59.Thm_P2M_GlobalTheory_ExpGTrans_fam_B_pull_88ae84d64707
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_3c.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of_globalFns
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar GlobalTheory.ThetaBaseChange
  GlobalTheory.ThetaSpecialise
set_option maxHeartbeats 1600000
namespace GlobalTheory
theorem _root_.solution : Laws → Laws2 → DVR.TwistBaseChangeStatement → ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (I : Ideal R) (I' : Ideal R'), AdmBase R I → AdmBase R' I' → ∀ (φ : R →+* R') (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : Unif I D A G) (G' : Over (Spec (CommRingCat.of R'))) [GrpObj G'] [IsCommMonObj G'] (bc : G' ≅ (Over.pullback (specOf φ)).obj G), IsMonHom bc.hom → ∀ (A' : PolAV (Spec (CommRingCat.of (FractionRing R')))) (D' : DegData R' I') (hD : IsPullDeg φ D.toPre D'.toPre) (U' : Unif I' D' A' G'), IsPullUnif φ hD bc U U' → IsSemiAbelian G → ∀ (S : Type) [CommRing S] [IsDomain S] [ValuationRing S] (σ : R →+* S) (F : Type) [Field F] [Algebra (FractionRing R) F] (ιF : S →+* F), Function.Injective ιF → ∀ (ρ : TF (R := R) F ⟶ (Over.mk (specOf σ))), ρ.left = specOf ιF → ∀ (F' : Type) [Field F'] [Algebra (FractionRing R') F'] (π : S →+* F'), IsLocalHom π → (∀ r : R, π (σ r) = algebraMap (FractionRing R') F' (algebraMap R' (FractionRing R') (φ r))) → ∀ (k : ℕ), 1 ≤ k → ∀ (gp : GtPt D.toPre (Over.mk (specOf σ))) (p₀ : QkPt D.toPre F k) (p₁ : QkPt D'.toPre F' k), GtPt.IsPullF F ρ.left gp p₀.g → p₁.y = hD.xe.symm p₀.y → p₁.g.b.left ≫ (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf φ)) = specOf π ≫ gp.b.left → (∀ χ, Geo.Tor.PMaps hD.w (DegPre.gtφ D'.toPre F' p₁.g.b χ) (DegPre.gtφT D.toPre (Over.mk (specOf σ)) gp.b (hD.xe χ)) DegPre.gtε (p₁.g.s χ) (gp.s (hD.xe χ)) (specOf π)) → ∀ (xS : (Over.mk (specOf σ)) ⟶ G) (x : TFK (R := R) F ⟶ A.A) (x' : TFK (R := R') F' ⟶ A'.A), x.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R) = ρ.left ≫ xS.left → x'.left ≫ U'.gen.inv.left ≫ pullback.fst G'.hom (jK R') ≫ bc.hom.left ≫ pullback.fst G.hom (specOf φ) = specOf π ≫ xS.left → QkToAkU U.toUnifPre F k p₀ x → QkToAkU U'.toUnifPre F' k p₁ x' := by
  intro hL _ hT R R' _ _ _ _ I I' hR _ φ D A G _ _ U G' _ _ bc hbc A' D' hD U' hU hsa S _ _ _ σ F _ _ g hg ρ hρ F' _ _
    π hπl hπ k hk gp p₀ p₁ h₁ h₂ h₃ h₄ xS x x' hx hx' H w' hw'
  have hG := hL.globalFns
  obtain ⟨wL, hwL, -, -, hlev⟩ := (isPullUnif_iff_stalks R R' I I' φ D D' hD A A' G G' bc U U').1 hU
  obtain ⟨w, hw⟩ := U.ext
  obtain ⟨hx1, H⟩ := H w hw
  have gA := grp_generic U.toUnifPre
  have gΨ : IsGrpPullback G' G (specOf φ) (bc.hom.left ≫ pullback.fst G.hom (specOf φ)) :=
    ((isGrpPullback_of_iso bc).comp (isGrpPullback_pullback G (specOf φ))).congr (Category.id_comp _) rfl
  have gA' := (grp_generic U'.toUnifPre).comp gΨ
  have hτ : specOf g ≫ specOf σ = jFK (R := R) F ≫ jK R := (congrArg (· ≫ specOf σ) hρ).symm.trans (Over.w ρ)
  have hτ' : specOf π ≫ specOf σ = jFK (R := R') F' ≫ jK R' ≫ specOf φ := by
    rw [jFK, jK, specOf, specOf, specOf, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun q => Spec.map (CommRingCat.ofHom q)) (RingHom.ext hπ : π.comp σ =
      ((algebraMap (FractionRing R') F').comp (algebraMap R' (FractionRing R'))).comp φ)
  have hx₁ : specOf g ≫ xS.left = x.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R) :=
    (congrArg (· ≫ xS.left) hρ).symm.trans hx.symm
  have hx₂ : specOf π ≫ xS.left = x'.left ≫ (U'.gen.inv.left ≫ pullback.fst G'.hom (jK R')) ≫
      bc.hom.left ≫ pullback.fst G.hom (specOf φ) := hx'.symm.trans (by simp only [Category.assoc])
  have := U.separated
  have hxS : xS ^ k = 1 := pow_eq_one_of_injective hg ρ hρ xS (by
    have e : pushHom gA (TFK (R := R) F) x = ρ ≫ xS := Over.OverMorphism.ext hx
    exact (congrArg (· ^ k) e).symm.trans ((map_pow _ _ _).symm.trans ((congrArg _ hx1).trans (map_one _))))
  have hx'1 : x' ^ k = 1 := by
    let o : Over.mk (jFK (R := R') F' ≫ jK R' ≫ specOf φ) ⟶ Over.mk (specOf σ) := Over.homMk (specOf π) hτ'
    exact pow_eq_one_of_push rfl gA' (x := o ≫ xS) hx₂.symm
      ((map_pow (preHom o) xS k).symm.trans ((congrArg _ hxS).trans (map_one _)))
  refine ⟨hx'1, fun θ' hθ' => ?_⟩
  obtain ⟨θS, rfl⟩ := TorsionThetaLocal.exists_theta_of_pow_eq_one _ G U.LG U.cubG S (specOf σ) k xS hxS
  have n₁ : U.gen.inv.left ≫ U.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, U.gen.inv_hom_id, Over.id_left]
  have n₂ : U'.gen.inv.left ≫ U'.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, U'.gen.inv_hom_id, Over.id_left]
  obtain ⟨u, hu, hu₁⟩ := exists_unpull hw _ n₁ rfl
  obtain ⟨u', hu', hu₁'⟩ := exists_unpull hw' _ n₂ rfl
  obtain ⟨v', T⟩ := exists_comp U'.LG.isLB wL u' ((isGen_iff _).1 hwL) hu' U.LG.isLB A'.isLB
  have hv' := (isGen_iff _).2 (T.pgen_comp U'.LG.isLB ((isGen_iff _).1 hwL) hu')
  obtain ⟨π₀, hπ₀⟩ : ∃ π₀ : (Over.mk (specOf σ) ⊗ G).left ⟶ Spec (CommRingCat.of S),
    π₀ = (fst (Over.mk (specOf σ)) G).left := ⟨_, rfl⟩
  obtain ⟨θ, mv, hθ, act, ps, ind⟩ := exists_side_map gA g hτ U.LG.isLB A.isLB u ((isGen_iff _).2 hu) k x θS hx₁
    π₀ hπ₀ (abelianBase A F) rfl
  obtain ⟨θ₀, mv', hθ₀, act', ps', -⟩ := exists_side_map gA' π hτ' U.LG.isLB A'.isLB v' hv' k x' θS hx₂
    π₀ hπ₀ (abelianBase A' F') rfl
  obtain ⟨aS, -, haS⟩ := exists_actMap U.LG.isLB θS (𝟙 _) π₀ (hπ₀.trans (Category.comp_id _).symm)
  obtain ⟨a', inj', ha'⟩ := exists_actMap A'.isLB θ₀ (𝟙 _) (abelianBase A' F') (Category.comp_id _).symm
  obtain ⟨e, he⟩ := exists_linearEquiv_expandsF hG U F hk w hw
  obtain ⟨e', he'⟩ := exists_linearEquiv_expandsF hG U' F' hk w' hw'
  obtain ⟨n, F₀, f, f', s, s', c, ν, ν', hν, hν', f₁, f₂, hs, hs', hspan, hc⟩ := exists_families hL hT hR φ D D' hD σ g hg
    ρ hρ π hπl hπ (hτ'.trans (Category.assoc _ _ _).symm) k hk gp p₀ p₁ h₁ h₂ h₃ h₄
  have := hsa.geomConnected
  have := hsa.quasiCompact
  choose τ hτE using fun i => exists_sec_expandsAt_of_integral_family R I hR D A G U.toUnifPre k
    (fun F => ((U.expand k hk).2 F).exists) (F₀ i) (f i) (f₁ i)
  have hΨ : ∀ _ : Fin 1, 𝟙 G'.left ≫ (bc.hom.left ≫ pullback.fst G.hom (specOf φ)) =
      (bc.hom.left ≫ pullback.fst G.hom (specOf φ)) ≫ 𝟙 G.left := fun _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm
  choose τ' hτ₁ using fun i => (SecPull.existsUnique_secPull _ _ _ _ _ _ _ U.LG.isLB U'.LG.isLB wL hwL (Fin 1)
    (fun _ => 𝟙 G'.left) (fun _ => 𝟙 G.left) (fun _ => (k : ℤ)) _ hΨ (τ i)).exists
  have hτE' : ∀ i m, U'.ExpandsAt m k (τ' i) (f' i) := fun i m => by
    obtain ⟨h, hh⟩ := hlev m
    exact expandsAt_transport R R' I I' D D' A A' G G' U.toUnifPre U'.toUnifPre _ hD.w hD.xe _ wL hD.w_gen hwL
      (ExpGTrans.famφB_pull hD) m m k h hh (τ i) (τ' i) (f i) (f' i) (hτ₁ i) (f₂ i) (hτE i m)
  obtain ⟨b, hb⟩ : ∃ b : Fin n → SecOver π₀ (LPow G U.LG.L (k : ℤ) (Over.mk (specOf σ))),
      ∀ i, IsPull (φ₁ := fun _ : Fin 1 => (snd (Over.mk (specOf σ)) G).left) (snd (Over.mk (specOf σ)) G).left
        (b i) (τ i) := by
    have pw : (snd (Over.mk (specOf σ)) G).left ≫ G.hom = π₀ ≫ Spec.map (CommRingCat.ofHom σ) := by
      rw [hπ₀]; exact (Over.w (snd (Over.mk (specOf σ)) G)).trans (Over.w (fst (Over.mk (specOf σ)) G)).symm
    exact ⟨fun i => pullOver U.LG.L _ pw (fun _ => (Category.comp_id _).symm) (τ i),
      fun i => isPull_pullOver pw (fun _ => (Category.comp_id _).symm) (τ i)⟩
  have E : ∀ i, e (mv (b i)) = s i := fun i => (he _ _).1 (expandsF_of_integral U.toUnifPre F hu₁ (τ i) (f i) (hτE i)
    (s i) (fun α y J hJ => (hs i α).sval _ hJ) _ (ps _ _ (hb i)))
  have E' : ∀ i, e' (mv' (b i)) = s' i := fun i => (he' _ _).1 (expandsF_of_integral U'.toUnifPre F' hu₁' (τ' i) (f' i)
    (hτE' i) (s' i) (fun α y J hJ => (hs' i α).sval _ hJ) _ (PSec.cancel T U.LG.isLB
      (fun _ => (Category.comp_id _).symm) (hτ₁ i) (by rw [Category.assoc (snd (TFK (R := R') F') A'.A).left]; exact ps' _ _ (hb i))))
  obtain ⟨ν₀, hν₀, Hν⟩ := H θ hθ
  obtain ⟨l, -, hl⟩ := TorsionImage.exists_smul_of_phiVal p₀ ν ν₀ hν hν₀
  obtain ⟨Φ', hΦ'⟩ := phiFun_of_globalFns hG R' I' D' F' k hk p₁ ν' hν'
  have m : ∀ i, mv (aS (b i)) = l • mv (∑ j, c i j • b j) := fun i => e.injective (by
    rw [map_smul, map_sum, map_sum]
    simp only [map_smulₛₗ, RingHom.id_apply, E]
    exact hl _ _ _ ((phiRel_iff hG p₀ ν hν _ _).1 (hc i).1) ((phiRel_iff hG p₀ ν₀ hν₀ _ _).1
      (Hν _ _ _ _ ((he _ _).2 (E i)) ((he _ _).2 rfl) (act _ _ ((haS _ _).2 rfl)))))
  have m₁ : ∀ i, mv' (aS (b i)) = a' (mv' (b i)) := fun i => ((ha' _ _).1 (act' _ _ ((haS _ _).2 rfl))).symm
  have m₂ : ∀ i, e' (mv' (∑ j, c i j • b j)) = Φ' (s' i) := fun i => by
    rw [map_sum, map_sum]
    simp only [map_smulₛₗ, RingHom.id_apply, E']
    exact (hΦ' _ _).1 (hc i).2
  obtain ⟨l', hl', m'⟩ : ∃ l' : F', l' ≠ 0 ∧ ∀ i, e' (a' (mv' (b i))) = l' • Φ' (s' i) := by
    by_cases z : ∀ i, s' i = 0
    · refine ⟨1, one_ne_zero, fun i => ?_⟩
      rw [e'.map_eq_zero_iff.1 ((E' i).trans (z i)), z i, map_zero, map_zero, map_zero, smul_zero]
    · obtain ⟨i, hi⟩ := not_forall.1 z
      have := U.smooth
      obtain ⟨l', hl', m'⟩ := exists_ratio hg mv mv' (ind inferInstance) _ _ l m
        ⟨i, fun h => hi (by rw [← E', inj' ((m₁ i).symm.trans (h.trans (map_zero _).symm)), map_zero])⟩
        ⟨i, fun h => hi (eq_zero_of_phiVal p₁ ν' _ ((phiRel_iff hG p₁ ν' hν' _ _).1 ((hΦ' _ _).2
          (by rw [← m₂, h, map_zero]))))⟩
      exact ⟨l', hl', fun i => by rw [← m₁, m', map_smul, m₂]⟩
  have key : e'.toLinearMap ∘ₗ a' ∘ₗ e'.symm.toLinearMap = l' • Φ' := LinearMap.ext_on_range hspan fun i => by
    refine Eq.trans ?_ (m' i)
    rw [← E']
    exact congrArg (fun q => e' (a' q)) (e'.symm_apply_apply _)
  obtain ⟨d, hd, hd'⟩ := exists_act_ratio hG A'.isAb A'.isLB θ₀ θ' (hθ₀.trans hθ'.symm) (abelianBase A' F') rfl
  obtain ⟨ν₁, hν₁, Hν₁⟩ := ProdTorsion.exists_phiRel_smul hG p₁ ν' hν' (d * l') (mul_ne_zero hd hl')
  refine ⟨ν₁, hν₁, fun t t₂ q q₂ X X₂ hA => ?_⟩
  obtain rfl := (he' _ _).1 X
  obtain rfl := (he' _ _).1 X₂
  have y : e' t₂ = (d * l') • Φ' (e' t) := by
    refine (congrArg e' (hd' t _ t₂ ((ha' _ _).2 rfl) hA)).trans ((map_smul e' _ _).trans ?_)
    rw [mul_smul]
    exact congrArg (d • ·) ((congrArg (fun q => e' (a' q)) (e'.symm_apply_apply _)).symm.trans
      (LinearMap.congr_fun key (e' t)))
  rw [y]
  exact Hν₁ _ _ ((hΦ' _ _).2 rfl)
end GlobalTheory
