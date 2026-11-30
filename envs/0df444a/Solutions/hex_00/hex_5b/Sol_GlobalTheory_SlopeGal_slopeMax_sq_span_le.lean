-- Prove2me | solution 1 for GlobalTheory.SlopeGal.slopeMax_sq_span_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:01:45.516152+00:00
-- url     : https://prove2.me/submissions/4ca4af01-e52e-4c9e-86c6-de92f909fa1e

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_a0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeExtendedLatticeGaloisLe
import Theorems.hex_bc.hex_29.Thm_GlobalTheory_SlopeGal_exists_top_step
import Theorems.hex_f3.hex_4f.Thm_GlobalTheory_SlopeGal_rk_deg_image
import Theorems.hex_da.hex_ee.Thm_GlobalTheory_SlopeGal_exists_coord
import Theorems.hex_48.hex_88.Thm_GlobalTheory_SlopeGal_inf_eq_span
import Theorems.hex_4c.hex_3e.Thm_GlobalTheory_SlopeGal_tw_mem_span
import Theorems.hex_2f.hex_57.Thm_GlobalTheory_SlopeGal_eq_sum_coord
import Theorems.hex_11.hex_c0.Thm_GlobalTheory_SlopeGal_norm_realize_gal
import Theorems.hex_5b.hex_be.Thm_GlobalTheory_SlopeGal_slope_sq_span_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_43.hex_d1.Thm_Formalism_HN_muChar
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0a.hex_cc.Thm_GlobalTheory_AllWt_slopeMax_slopeMin_eq
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeGal
open GlobalTheory.SlopeExt
namespace GlobalTheory.SlopeGal
theorem _root_.solution : ∀ (K K' V V' : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field K'] [NumberField K'] [Algebra K K'] [IsGalois K K'] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K' V'] [Module (𝓞 K') V'] [IsScalarTower (𝓞 K') K' V'] (N : (K →+* ℂ) → V → ℝ) (N' : (K' →+* ℂ) → V' → ℝ) (ι : V →ₛₗ[algebraMap K K'] V') (L : Submodule (𝓞 K) V), HasGram N → HasGram N' → (∀ σ x, N ((starRingEnd ℂ).comp σ) x = N σ x) → (∀ (n : ℕ) (b : Fin n → V), LinearIndependent K b → LinearIndependent K' (fun k => ι (b k))) → L.FG → L ≠ ⊥ → (∀ σ' x, N' σ' (ι x) = N (σ'.comp (algebraMap K K')) x) → slopeMax_sq N' (Submodule.span (𝓞 K') (ι '' (L : Set V))) ≤ slopeMax_sq N L := by
  intro K K' V V' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N N' ι L hg hg' hc hli hL h0 hN
  have hL' := (slope_sq_span_le ι L hg hg' hc hli hL h0 hN).1
  obtain ⟨⟨n, ⟨b, X⟩, hG⟩⟩ := id hg
  obtain ⟨⟨n', ⟨b', X'⟩, hG'⟩⟩ := id hg'
  letI : StarRing K := starRingOfComm
  letI : StarRing K' := starRingOfComm
  change IsGram b X N at hG
  change IsGram b' X' N' at hG'
  obtain ⟨c, hcc⟩ := exists_coord b ι (hli n b b.linearIndependent)
  set L' := Submodule.span (𝓞 K') (ι '' (L : Set V)) with hL'def
  have h0' : L' ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    refine (Submodule.ne_bot_iff _).2 ⟨ι v, Submodule.subset_span ⟨v, hv, rfl⟩, ?_⟩
    exact (hli 1 (fun _ => v) (linearIndependent_unique_iff.2 hv0)).ne_zero 0
  have hX' : ∀ v, IsUnit (X' v).det := fun v => (hG' v).1
  have hlat := (Formalism.HN.plLat K' V' _ b' X' hX' L' hL').1
  have hfg : ∀ M, M ≤ L' → M.FG := fun M hM => by
    haveI : IsNoetherian (𝓞 K') L' := isNoetherian_of_fg_of_noetherian L' hL'
    exact isNoetherian_submodule.1 inferInstance M hM
  obtain ⟨hsub, hmono, -, hrk, -⟩ := Formalism.HN.satBasic _ _ _ _ L' hlat
  obtain ⟨M, hM, hM0, hMd, hMt⟩ := exists_top_step _ hlat h0'
  let W : Submodule K' V' := Submodule.span K' (M : Set V')
  have hst : ∀ g : K' ≃ₐ[K] K', ∀ x ∈ M, tw b ι c g.toLinearMap x ∈ M := fun g x hx => by
    have h1 : twLat (b := b) (ι := ι) (c := c) g M ≤ L' := by
      rintro _ ⟨y, hy, rfl⟩
      exact tw_mem_span hcc g _ (hM hy)
    obtain ⟨e1, e2⟩ := rk_deg_image (Formalism.HermitianLatticesTheory.realize b' X') (tw b ι c g.toLinearMap) (hsub M hM) (hsub _ h1)
      (fun y => Iff.rfl) (fun y hy => by
        conv_rhs => rw [eq_sum_coord hcc _ (hM hy)]
        exact norm_realize_gal hG' hc ι hN b g (c y))
    exact hMt _ h1 (by rw [e1, e2, hMd]) ⟨x, hx, rfl⟩
  have hW : ∀ g : K' ≃ₐ[K] K', ∀ x ∈ W, tw b ι c g.toLinearMap x ∈ W := fun g x hx => by
    induction hx using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span (hst g x h)
    | zero => simp
    | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul a x _ h1 => rw [tw_smul]; exact W.smul_mem _ h1
  have hMW : L' ⊓ W.restrictScalars (𝓞 K') = M := by
    have h1 : M ≤ L' ⊓ W.restrictScalars (𝓞 K') := fun x hx => ⟨hM hx, Submodule.subset_span hx⟩
    have h2 : Formalism.HN.rk (Formalism.HermitianLatticesTheory.realize b' X') M =
        Formalism.HN.rk (Formalism.HermitianLatticesTheory.realize b' X') (L' ⊓ W.restrictScalars (𝓞 K')) := by
      rw [(Formalism.HN.plLat K' V' _ b' X' hX' M (hfg M hM)).2.1,
        (Formalism.HN.plLat K' V' _ b' X' hX' _ (hfg _ inf_le_left)).2.1, Formalism.HN.rkK, Formalism.HN.rkK,
        le_antisymm (Submodule.span_mono (R := K') h1) (Submodule.span_le.2 fun x hx => hx.2)]
    refine le_antisymm (hMt _ inf_le_left ?_) h1
    rw [← h2, ← hMd]
    exact (hmono _ _ h1 inf_le_left).2 h2
  rw [hL'def, inf_eq_span hcc hW L] at hMW
  set M₀ : Submodule (𝓞 K) V := L ⊓ (W.comap ι).restrictScalars (𝓞 K) with hM₀
  have hM₀fg : M₀.FG := by
    haveI : IsNoetherian (𝓞 K) L := isNoetherian_of_fg_of_noetherian L hL
    exact isNoetherian_submodule.1 inferInstance M₀ inf_le_left
  have hM₀0 : M₀ ≠ ⊥ := fun h => hM0 (by rw [← hMW, h]; simp)
  have h1 := (slope_sq_span_le ι M₀ hg hg' hc hli hM₀fg hM₀0 hN).2
  rw [hMW, slope_sq_eq hG' (hfg M hM), slope_sq_eq hG hM₀fg] at h1
  rw [(slopeMax_slopeMin_eq hG' hL' h0').1, (slopeMax_slopeMin_eq hG hL h0).1]
  have h2 : Formalism.HN.slope (Formalism.HermitianLatticesTheory.realize b' X') M = Formalism.HN.muMax (Formalism.HermitianLatticesTheory.realize b' X') L' :=
    (div_eq_iff (Nat.cast_ne_zero.2 fun h => hM0 ((hrk M hM).1 h))).2 hMd
  have hlat₀ := (Formalism.HN.plLat K V _ b X (fun v => (hG v).1) L hL).1
  have h3 : Formalism.HN.slope (Formalism.HermitianLatticesTheory.realize b X) M₀ ≤ Formalism.HN.muMax (Formalism.HermitianLatticesTheory.realize b X) L :=
    (div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h =>
      hM₀0 (((Formalism.HN.satBasic _ _ _ _ L hlat₀).2.2.2.1 M₀ inf_le_left).1 h)))).2
      (((Formalism.HN.muChar _ _ _ _ L hlat₀ h0).1 _).1 le_rfl M₀ inf_le_left)
  unfold Formalism.HN.muDef at h1
  unfold Formalism.HN.muMaxDef
  linarith
end GlobalTheory.SlopeGal
