-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Chg.Ratio.exists_isRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:58:11.017154+00:00
-- url     : https://prove2.me/submissions/cc4475ea-4615-4499-87f4-a51a7811c5df

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_b3.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DegreeReindexedCoords
import Theorems.hex_ba.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Chg_Ratio_prod_comp_zpow
import Theorems.hex_e5.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Chg_Ratio_isCmp_unique
import Theorems.hex_f0.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Chg_Ratio_IsCmp_ne_zero
import Theorems.hex_15.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Chg_Ratio_IsCmp_smul
import Theorems.hex_07.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Chg_Ratio_conj_mem_mcPts
import Theorems.hex_72.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Chg_Ratio_IsCmp_conj
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_9b.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isBlockMap_blkV
import Theorems.hex_6b.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Chg_restr_ne
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_96.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_zpow
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_8c.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_zpow
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2e.hex_fe.Thm_GlobalTheory_T_complex_points_iff_centres
import Theorems.hex_05.hex_8b.Thm_GlobalTheory_T_valAt_iff_value_at
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_6f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_blkV
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.Ratio
open MvPolynomial
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)]
  [∀ k, Fintype (J k)] {Ω Ω₀ : Type} [Field Ω] [Field Ω₀]
namespace GlobalTheory.CompanionTheory.Ar.Chg.Ratio
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω Ω₀ : Type) [Field Ω] [Field Ω₀] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (i : Ω₀ →+* Ω) (K₀ K : Type) [Fintype K₀] [Fintype K] (J₀ : K₀ → Type) (J : K → Type) [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)] (y₀ : (Σ k, J₀ k) → Ω₀) (y : (Σ k, J k) → Ω) (bk : K₀ → K) (bx : ∀ k, J₀ k ≃ J (bk k)) (a : K → ℤ) (a₀ : K₀ → ℤ) (e : Ω) (e₀ : Ω₀), CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → (∀ q : X, genPt ξ ⤳ q) → Function.Injective bk → (∀ k a, y ⟨bk k, bx k a⟩ = i (y₀ ⟨k, a⟩)) → (∀ (z : Spec (CommRingCat.of ℂ) ⟶ X) (w : (Σ k, J k) → ℂ), CoordsAt ξ y z w → ∀ (c : (k : K) → J k) (c₀ : (k : K₀) → J₀ k), (∀ k, w ⟨k, c k⟩ ≠ 0) → (∀ k, w (blkV bk bx ⟨k, c₀ k⟩) ≠ 0) → ∃ u : ℂ, u ≠ 0 ∧ ValAt ξ z (i ((∏ k, y₀ ⟨k, c₀ k⟩ ^ a₀ k) * e₀) / ((∏ k, y ⟨k, c k⟩ ^ a k) * e)) u) → ∃ φ : ((Σ k, J k) → ℂ) → ℝ, (∀ z ∈ mcPts (mCoordIdeal y), 0 < φ z) ∧ (∀ z ∈ mcPts (mCoordIdeal y), φ (fun p => starRingEnd ℂ (z p)) = φ z) ∧ (∀ z ∈ mcPts (mCoordIdeal y), ∀ c : K → ℂ, (∀ k, c k ≠ 0) → φ (fun p => c p.1 * z p) = (∏ k, ‖c k‖ ^ (a - pullDeg bk a₀) k) * φ z) ∧ (∀ z ∈ mcPts (mCoordIdeal y), ∃ (V : Set ((Σ k, J k) → ℂ)) (F : ((Σ k, J k) → ℂ) → ℂ), IsOpen V ∧ z ∈ V ∧ AnalyticOnNhd ℂ F V ∧ ∀ z' ∈ V ∩ mcPts (mCoordIdeal y), F z' ≠ 0 ∧ φ z' = ‖F z'‖) ∧ IsRatio ξ y y₀ bk bx i a a₀ e e₀ φ := by
  intro X Ω Ω₀ _ _ ξ i K₀ K _ _ J₀ J _ _ y₀ y bk bx a a₀ e e₀ hT hall hbk hy hU
  classical
  have hval : ∀ (z : Spec (CommRingCat.of ℂ) ⟶ X) (w : (Σ k, J k) → ℂ), CoordsAt ξ y z w →
      ∀ (c : (k : K) → J k) (c₀ : (k : K₀) → J₀ k), (∀ k, w ⟨k, c k⟩ ≠ 0) → (∀ k, w (blkV bk bx ⟨k, c₀ k⟩) ≠ 0) →
      ∃ u : ℂ, u ≠ 0 ∧ ValAt ξ z (cmpFn i y₀ y a a₀ e e₀ c c₀) u ∧
        IsCmp i y₀ y bk bx a a₀ e e₀ w (cmpVal bk bx a a₀ w c c₀ u) := by
    intro z w hw c c₀ h1 h2
    obtain ⟨u, hu, hv⟩ := hU z w hw c c₀ h1 h2
    exact ⟨u, hu, hv, c, c₀, u, h1, h2, hu,
      (GlobalTheory.T.valAt_iff_value_at X Ω ξ K J y hT z w (hall _) hw _ _).1 hv, rfl⟩
  have hex : ∀ w ∈ mcPts (mCoordIdeal y), ∃ t, IsCmp i y₀ y bk bx a a₀ e e₀ w t := by
    intro w hm
    obtain ⟨z, -, hw⟩ := (GlobalTheory.T.complex_points_iff_centres X Ω ξ K J y hT w).1 hm
    choose c hc using hw.1
    choose c₀ hc₀ using restr_ne (isBlockMap_blkV bx hbk) hm.1
    obtain ⟨u, -, -, h⟩ := hval z w hw c c₀ (fun k => (hc k).ne_zero) hc₀
    exact ⟨_, h⟩
  let ψ : ((Σ k, J k) → ℂ) → ℂ := fun w =>
    if h : ∃ t, IsCmp i y₀ y bk bx a a₀ e e₀ w t then h.choose else 1
  have hψ : ∀ w ∈ mcPts (mCoordIdeal y), ∀ t, IsCmp i y₀ y bk bx a a₀ e e₀ w t → ψ w = t := by
    intro w hm t ht
    have h : ∃ t, IsCmp i y₀ y bk bx a a₀ e e₀ w t := ⟨t, ht⟩
    simp only [ψ, dif_pos h]
    exact isCmp_unique hT hy hm h.choose_spec ht
  refine ⟨fun w => ‖ψ w‖, fun w hm => ?_, fun w hm => ?_, fun w hm s hs => ?_, fun w hm => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hex w hm
    simpa [hψ w hm t ht] using ht.ne_zero
  · obtain ⟨t, ht⟩ := hex w hm
    show ‖ψ _‖ = ‖ψ w‖
    rw [hψ w hm t ht, hψ _ (conj_mem_mcPts hm) _ ht.conj, Complex.norm_conj]
  · obtain ⟨t, ht⟩ := hex w hm
    obtain ⟨hm', ht'⟩ := ht.smul hT hm hs
    show ‖ψ _‖ = _ * ‖ψ w‖
    have n : ∀ k, ‖s k‖ ≠ 0 := fun k => norm_ne_zero_iff.2 (hs k)
    rw [hψ w hm t ht, hψ _ hm' _ ht', norm_mul, norm_div, norm_prod, norm_prod]
    congr 1
    simp only [norm_zpow, Pi.sub_apply, zpow_sub₀ (n _), Finset.prod_div_distrib]
    rw [prod_comp_zpow hbk (fun k => ‖s k‖) a₀]
  · obtain ⟨t, c, c₀, u, h1, h2, -, ⟨d, g, h, hg, hh, hy0, heq, hz0, -⟩, -⟩ := hex w hm
    let G : ((Σ k, J k) → ℂ) → ℂ := fun x => eval x (map (Int.castRingHom ℂ) g)
    let H : ((Σ k, J k) → ℂ) → ℂ := fun x => eval x (map (Int.castRingHom ℂ) h)
    have aG : AnalyticOnNhd ℂ G Set.univ := AnalyticOnNhd.eval_mvPolynomial _
    have aH : AnalyticOnNhd ℂ H Set.univ := AnalyticOnNhd.eval_mvPolynomial _
    have cH : Continuous H := MvPolynomial.continuous_eval _
    let V : Set ((Σ k, J k) → ℂ) := {x | H x ≠ 0} ∩ ((⋂ k, {x | x ⟨k, c k⟩ ≠ 0}) ∩
      ⋂ k, {x | x (blkV bk bx ⟨k, c₀ k⟩) ≠ 0})
    have oV : IsOpen V := by
      refine (isOpen_ne_fun cH continuous_const).inter ((isOpen_iInter_of_finite fun k => ?_).inter
        (isOpen_iInter_of_finite fun k => ?_))
      · exact isOpen_ne_fun (continuous_apply _) continuous_const
      · exact isOpen_ne_fun (continuous_apply _) continuous_const
    have mV : ∀ x ∈ V, H x ≠ 0 ∧ (∀ k, x ⟨k, c k⟩ ≠ 0) ∧ ∀ k, x (blkV bk bx ⟨k, c₀ k⟩) ≠ 0 := by
      intro x hx
      exact ⟨hx.1, fun k => Set.mem_iInter.1 hx.2.1 k, fun k => Set.mem_iInter.1 hx.2.2 k⟩
    refine ⟨V, fun x => cmpVal bk bx a a₀ x c c₀ (G x / H x), oV, ?_, ?_, ?_⟩
    · exact ⟨hz0, Set.mem_iInter.2 h1, Set.mem_iInter.2 h2⟩
    · intro x hx
      obtain ⟨x1, x2, x3⟩ := mV x hx
      have pr1 : ∀ p : Σ k, J k, AnalyticAt ℂ (fun x : (Σ k, J k) → ℂ => x p) x := fun p =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Σ k, J k => ℂ) p).analyticAt x
      refine ((((aG x (Set.mem_univ _)).fun_div (aH x (Set.mem_univ _)) x1).fun_mul
        (Finset.analyticAt_fun_prod _ fun k _ => ?_)).fun_div
        (Finset.analyticAt_fun_prod _ fun k _ => ?_) ?_)
      · exact (pr1 _).zpow (x2 k)
      · exact (pr1 _).zpow (x3 k)
      · exact Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (x3 k)
    · rintro x ⟨hx, hxm⟩
      obtain ⟨x1, x2, x3⟩ := mV x hx
      obtain ⟨z, hz, hw⟩ := (GlobalTheory.T.complex_points_iff_centres X Ω ξ K J y hT x).1 hxm
      have hv : GroundTheory.Heights₂.Heights.LowerBoundFree.IsValueAt y (cmpFn i y₀ y a a₀ e e₀ c c₀) x (G x / H x) :=
        ⟨d, g, h, hg, hh, hy0, heq, x1, rfl⟩
      obtain ⟨u, hu, hu', hc⟩ := hval z x hw c c₀ x2 x3
      have e1 : u = G x / H x :=
        CxVal.unique hu' ((GlobalTheory.T.valAt_iff_value_at X Ω ξ K J y hT z x hz hw _ _).2 hv)
      rw [e1] at hc hu
      exact ⟨hc.ne_zero, by show ‖ψ x‖ = _; rw [hψ x hxm _ hc]⟩
  · intro z w hw c c₀ h1 h2
    have hm : w ∈ mcPts (mCoordIdeal y) := (GlobalTheory.T.complex_points_iff_centres X Ω ξ K J y hT w).2 ⟨z, hall _, hw⟩
    obtain ⟨u, hu, hv, hc⟩ := hval z w hw c c₀ h1 h2
    refine ⟨u, hu, hv, ?_⟩
    have n : (∏ k, ‖w (blkV bk bx ⟨k, c₀ k⟩)‖ ^ a₀ k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (h2 k))
    show ‖ψ w‖ * _ = _
    rw [hψ w hm _ hc]
    simp only [cmpVal, norm_div, norm_mul, norm_prod, norm_zpow]
    field_simp
end GlobalTheory.CompanionTheory.Ar.Chg.Ratio
