-- Prove2me | solution 1 for GlobalTheory.KnownTwist.exists_isTranslate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:35:19.032736+00:00
-- url     : https://prove2.me/submissions/61dffd79-ec89-4274-9493-e87a13ac900e

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_a1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyNormalFormDetRatioTwoTorsionTranslateStatement
import Definitions.hex_66.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfPolarizedPullbackStatement
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedIsoPullbackMulByM
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOrigin
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslate
import Theorems.hex_6f.hex_94.Thm_GlobalTheory_KnownTwist_gm_map
import Theorems.hex_7d.hex_fa.Thm_GlobalTheory_KnownTwist_val_map
import Theorems.hex_6a.hex_16.Thm_GlobalTheory_KnownTwist_eSec_trl
import Theorems.hex_c9.hex_89.Thm_GlobalTheory_KnownTwist_comp_sq
import Theorems.hex_cc.hex_fe.Thm_GlobalTheory_KnownTwist_trl_trl_inv
import Theorems.hex_6d.hex_51.Thm_GlobalTheory_KeyKa_exists_normalised_mulPull
import Theorems.hex_a7.hex_aa.Thm_GlobalTheory_KeyOnPol_exists_unit
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_fe.hex_82.Thm_GlobalTheory_SimilUnit_IsVal_exists_unit
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_d5.hex_a9.Thm_GlobalTheory_SimilUnit_IsVal_zpow
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_14.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_iso
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_75.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_H1_dim_unique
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
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.KnownTwist
open GlobalTheory.KeyEq (trl IsTrl)
namespace GlobalTheory.KnownTwist
theorem _root_.solution (laws : Out.Laws) {K : Type} [Field K] (y y' : KeyIn K) (e : y'.P.A ≅ y.P.A)
    (t : 𝟙_ (Over (Sp K)) ⟶ y.P.A) [he : IsMonHom e.hom] (ht : t ^ 2 = 1)
    (hL : LBIso y'.P.L (y.P.L.pull (e.hom ≫ trl y.P.A t).left)) :
    ∃ (y₁ : KeyIn K) (ν : Kˣ), y₁.P = y'.P ∧ IsTranslate y₁ y t ν := by
  obtain ⟨w, hw⟩ := hL
  replace hw := (isGen_iff w).1 hw
  have hg : y'.P.g = y.P.g := by
    obtain ⟨z, -⟩ := y'.th_ne (default : PrimeSpectrum K)
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    have := y.P.smoothDim
    have h : SmoothOfRelativeDimension (0 + y.P.g) (e.hom.left ≫ y.P.A.hom) := inferInstance
    rw [Over.w, zero_add] at h
    exact H1.dim_unique _ y'.P.smoothDim h z
  obtain ⟨mu, hmu, hv⟩ := KeyKa.exists_normalised_mulPull laws K y 2
  obtain ⟨rp, hrp⟩ := DVR.exists_gen_of_local (V := K) y.P.L y.P.isLB (K := PUnit) (fun _ => t.left) (fun _ => 1)
  obtain ⟨rig, hrig, hm⟩ := H1.exists_gen_move y.P.isLB y'.P.isLB w hw (K := PUnit) (fun _ => t.left)
    (fun _ => eSec y'.P.A) (fun _ => 1) (𝟙 _) (fun _ => (eSec_trl e.hom t).trans (Category.id_comp _).symm) rp hrp
  obtain ⟨th, hth⟩ := sec_pull_down hw y.P.isLB y'.P.isLB y.th
  have hne : ∀ s : Sp K, ∃ x : y'.P.A.left, y'.P.A.hom x = s ∧ x ∈ Out.nonzeroLocus th := by
    intro s
    obtain ⟨z, -, hz⟩ := y.th_ne s
    have hs : (trl y.P.A t⁻¹ ≫ e.inv).left ≫ (e.hom ≫ trl y.P.A t).left = 𝟙 _ := by
      rw [← Over.comp_left, Category.assoc, e.inv_hom_id_assoc, trl_trl_inv, Over.id_left]
    obtain ⟨x, rfl⟩ : ∃ x, (e.hom ≫ trl y.P.A t).left x = z := ⟨_, congrArg (fun q => q z) hs⟩
    obtain ⟨j, hj, u⟩ := (mem_nonzeroLocus _ _).1 hz
    obtain ⟨k, hk⟩ := exists_chart y'.P.isLB x
    refine ⟨x, Subsingleton.elim (α := PrimeSpectrum K) _ _, (mem_nonzeroLocus _ _).2 ⟨k, hk, ?_⟩⟩
    have u₁ : IsUnit (gs (e.hom ≫ trl y.P.A t).left x _ (y.th.f j)) := by
      rw [gs_stalkMap _ x _ hj]; exact u.map _
    have e := hth _ (𝟙 _) x j k hj hk
    rw [Category.id_comp] at e
    exact isUnit_of_mul_isUnit_right (e ▸ u₁)
  have hb : IsLieBasis (fun i : Fin y'.P.g => y.v (i.cast hg) ≫ e.inv) := by
    refine Chart.isLieBasis_iso e ?_
    simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
    have : ∀ (n : ℕ) (h : n = y.P.g), IsLieBasis (fun i : Fin n => y.v (i.cast h)) := by
      rintro _ rfl; exact y.basis
    exact this _ hg
  obtain ⟨u, hu⟩ := (((SimilUnit.IsVal.pull hmu t.left).mul (SimilUnit.IsVal.pull y.rig_gen (𝟙 _)).inv).mul
    ((SimilUnit.IsVal.pull hrp (𝟙 _)).zpow (-4)).inv).exists_unit y.P.isLB (fun U _ h => by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, comp_sq t ht, Category.comp_id,
        Category.id_comp, Fintype.prod_unique, zpow_one]
      generalize h (eSec y.P.A) = a
      generalize h t.left = b
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_one]
      module)
  let ν : Kˣ := Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom u
  have hν : unitOn ν = u := Units.ext (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of K)) u.val)
  refine ⟨⟨y'.P, y'.g_pos, rig, hrig, th, hne, _, hb⟩, ν, rfl, e, hg, w, mu, rp, ht, he, hw, hmu, hrp,
    fun i => by simp, hth, hm, fun Z r z J hJ => ?_, fun Z r z J hJ => ?_⟩
  · have a := val_map y.rig r (𝟙 _) z hJ
    rw [Category.comp_id] at a
    refine (val_map mu r _ z hJ).trans ?_
    rw [a, ← map_zpow]
    exact congrArg _ (hv (r z) _ fun ψ => hJ (r ≫ ψ))
  · have a := val_map y.rig r (𝟙 _) z hJ
    have b := val_map rp r (𝟙 _) z hJ
    have c := gm_map r (𝟙 _) z ⊤ trivial u
    rw [Category.comp_id] at a b c
    refine (val_map mu r _ z hJ).trans ?_
    rw [a, hν]
    erw [b, c]
    rw [← map_zpow, ← map_mul, ← map_mul]
    have d := Units.ext ((hu (r z) _ fun ψ => hJ (r ≫ ψ)).trans (gs_unit _ _ ⊤ trivial _))
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at d
    refine congrArg _ (d.trans ?_)
    exact mul_right_comm _ _ _
end GlobalTheory.KnownTwist
