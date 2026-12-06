-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CMMirror.mirData_tInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:26:58.438314+00:00
-- url     : https://prove2.me/submissions/63486147-0e41-4a9e-bf3c-26a1c6edecd5

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_25.hex_70.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_map
import Theorems.hex_a8.hex_c6.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_tInv
import Theorems.hex_77.hex_93.Thm_GlobalTheory_CompanionTheory_CMMirror_bdet_tInv
import Theorems.hex_04.hex_4a.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_mem_kGL
import Theorems.hex_e6.hex_5d.Thm_GlobalTheory_CompanionTheory_CMMirror_map_mem_kGL
import Theorems.hex_c3.hex_dd.Thm_GlobalTheory_CompanionTheory_CMMirror_map_i
import Theorems.hex_9f.hex_c7.Thm_GlobalTheory_CompanionTheory_CMMirror_lg_bdet
import Theorems.hex_c9.hex_56.Thm_GlobalTheory_CompanionTheory_CMMirror_lg_det
import Theorems.hex_ff.hex_37.Thm_GlobalTheory_CompanionTheory_CMMirror_comap_tInv
import Theorems.hex_c9.hex_1d.Thm_GlobalTheory_CompanionTheory_CMMirror_cont_mp
import Theorems.hex_24.hex_16.Thm_GlobalTheory_CompanionTheory_CMMirror_cont_tInv
import Theorems.hex_c5.hex_79.Thm_GlobalTheory_CompanionTheory_CMMirror_one_toIdele
import Theorems.hex_9b.hex_d7.Thm_GlobalTheory_CompanionTheory_CMMirror_isHt_sub
import Theorems.hex_cb.hex_5f.Thm_GlobalTheory_CompanionTheory_CMMirror_isHt_neg
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_CompanionTheory_CMMirror_isHt_inv
import Theorems.hex_d0.hex_4a.Thm_GlobalTheory_CompanionTheory_CMMirror_htGL_val
import Theorems.hex_df.hex_31.Thm_GlobalTheory_CompanionTheory_CMMirror_htGL_univ
import Theorems.hex_e7.hex_d8.Thm_GlobalTheory_CompanionTheory_CMMirror_ht_mirror
import Theorems.hex_c5.hex_bf.Thm_GlobalTheory_CompanionTheory_CMMirror_diag_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp
import Theorems.hex_33.hex_58.Thm_GlobalTheory_ThK_Dbl_IsEmb_par


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.CMMirror
theorem _root_.solution (hc : Continuous (eqv F E))
    (hi : ∀ x : E, eqv F E (inclR (F := F) (AF F) x) = algebraMap E 𝔸[E] x) (σ : E →ₐ[F] E) (χ : Chr F E)
    (hG : (adCM σ χ).Good) (hB : BdetLaw) (hE : ExtLaw) (hP : ParLaw) [T2Space (GL ι (AE F E))]
    (two : 2 ≤ Fintype.card ι) (i₀ i₁ : ι) :
    MirData (tInv.comp (mpp F E ι)) ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) i₁ i₀ 1 1 1
      (fun g => (adCM σ χ).htGL {i₁}ᶜ g - (adCM σ χ).htGL Set.univ g) ((adCM σ χ).htGL {i₀})
      (fun g => - (adCM σ χ).htGL Set.univ g) := by
  have hP0 := fun s : Set ι => (hP E (AE F E) (adCM σ χ) hG ι 1 s).1
  have hL := hG.toGoodL
  have htop : IsHt ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) ⊤ ((adCM σ χ).htGL Set.univ) := by
    have h := hP0 Set.univ
    rw [h.2.2.2.2] at h
    exact h.2.2.2.1
  have hη : IsHt ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) (stab (AE F E) ({i₁}ᶜ : Set ι))
      (fun g => (adCM σ χ).htGL {i₁}ᶜ g - (adCM σ χ).htGL Set.univ g) := isHt_sub (hP0 _).2.2.2.1 htop
  have hη' := (hP0 {i₀}).2.2.2.1
  have htp : ∀ p : GL ι (AE F E), (tInv.comp (mpp F E ι)) p = mpp F E ι (tInv p) := fun p => tInv_map _ p
  have hmem : ∀ (s : Set ι) (p : GL ι (AE F E)), (tInv.comp (mpp F E ι)) p ∈ stab 𝔸[E] s → p ∈ stab (AE F E) sᶜ :=
    fun s p hp => by
      have : p ∈ (stab 𝔸[E] s).comap (tInv.comp (mpp F E ι)) := hp
      rwa [comap_tInv] at this
  have hr : ∀ x : GL ι E, (tInv.comp (mpp F E ι)) (Matrix.GeneralLinearGroup.map (adCM σ χ).i x) =
      Matrix.GeneralLinearGroup.map (adStd E).i (tInv x) := fun x => by
    rw [htp, ← tInv_map, map_i σ χ hi]
    exact tInv_map _ _
  refine
    { two := two
      sq := mul_one 1
      cont := cont_tInv.comp (cont_mp hc)
      cpt := hL.kcpt ι
      piK := fun κ hκ => ⟨tInv (mpp F E ι κ), tInv_mem_kGL _ _ (map_mem_kGL σ χ κ hκ), by
        rw [diag_one, mul_one, one_mul]; rfl⟩
      piΓ := ?_
      trans := ?_
      par := by rw [comap_tInv]; exact (hP0 _).1
      par' := by rw [comap_tInv, compl_compl]; exact (hP0 _).1
      ht := by rw [comap_tInv]; exact hη
      ht' := by rw [comap_tInv, compl_compl]; exact hη'
      htl := isHt_neg htop
      val := ?_
      val' := ?_
      vall := ?_ }
  · rintro _ ⟨x, rfl⟩
    exact ⟨tInv x, (hr x).symm⟩
  · rintro s - g ⟨x, rfl⟩
    refine ⟨_, ⟨tInv x, rfl⟩, ?_⟩
    rw [hr, tInv_tInv, mul_inv_cancel]
    exact one_mem _
  · intro p hp
    have hp' := hmem _ p hp
    refine ⟨(one_toIdele _).symm, ?_⟩
    rw [htp, lg_bdet σ χ, bdet_tInv]
    have h1 := ht_mirror _ hL hB hE i₁ p⁻¹ (inv_mem hp')
    have h2 := isHt_inv hη p hp'
    linarith
  · intro p hp
    have hp' := hmem _ p hp
    rw [compl_compl] at hp'
    refine ⟨(one_toIdele _).symm, ?_⟩
    rw [htp, lg_bdet σ χ, bdet_tInv, ← htGL_val _ hL hB hE _ p⁻¹ (inv_mem hp'), isHt_inv hη' p hp', neg_neg]
  · intro g
    have hb := fun x : GL ι (AE F E) => (hB E (AE F E) (adCM σ χ) hL ι Set.univ).2.2.2.2.2 x
    rw [htp, lg_det σ χ, ← hb, bdet_tInv, hb, ← htGL_univ _ hL hB hE, isHt_inv htop g (Subgroup.mem_top g)]
end GlobalTheory.CompanionTheory.CMMirror
