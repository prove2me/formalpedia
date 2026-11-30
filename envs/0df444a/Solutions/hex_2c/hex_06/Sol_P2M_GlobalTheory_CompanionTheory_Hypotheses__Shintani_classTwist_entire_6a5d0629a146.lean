-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classTwist_entire_6a5d0629a146
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:08.761462+00:00
-- url     : https://prove2.me/submissions/d554d572-e330-4e44-8293-9725c1a50873

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
import Theorems.hex_30.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_goodWeight_coneWeight_8e07fd57c128
import Theorems.hex_bb.hex_9b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_le_iff_mem_mul_of_span_0f325339b9e2
import Theorems.hex_73.hex_7a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_absNorm_5084c2be36ce
import Theorems.hex_50.hex_18.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_embedding_conePt_6627108449da
import Theorems.hex_0d.hex_15.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_totPos_conePt_ae0b8277b65f
import Theorems.hex_9e.hex_1a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneTerm_eq_absNorm_cpow_52a3d41d379c
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution : AbelContinuation → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔣 𝔞 𝔟 𝔠 : Ideal (𝓞 F)) (J : Type) [Fintype J]
  (r : J → ℕ) (y : J → 𝓞 F) (v : ∀ j, Fin (r j) → 𝓞 F), ClassParam 𝔣 𝔞 𝔟 r y v → 𝔠.IsPrime → (Ideal.absNorm 𝔠).Prime →
    (∀ j i, v j i ∉ 𝔠 * 𝔟) →
    ∃ T : ℂ → ℂ, Differentiable ℂ T ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} =>
        (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) (T s)) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ q : ℚ, T (1 - (k : ℂ)) = (q : ℂ) := by
  intro AC F _ _ _ 𝔣 𝔞 𝔟 𝔠 J _ r y v hP hc hl hv'
  obtain ⟨hb, hy, hv, hr, e, he⟩ := hP
  haveI : Fintype (F →+* ℝ) := Fintype.ofEquiv _ (realEmbeddingsEquiv F).symm
  have hcard : Fintype.card (F →+* ℝ) = Module.finrank ℚ F := by
    rw [Fintype.card_congr (realEmbeddingsEquiv F), Embeddings.card]
  have key := fun j => AC (F →+* ℝ) (r j) (Ideal.absNorm 𝔠) (fun σ i => σ (v j i : F)) (fun σ => σ (y j : F))
    (coneWeight (Ideal.absNorm 𝔠) (𝔠 * 𝔟) (y j) (v j)) (by rw [hcard]; exact hr j) hl.pos
    (fun σ i => (hv j i).2 σ) (fun σ => (hy j).2 σ)
    (goodWeight_coneWeight hb hl (hy j).1 (fun i => (hv j i).1) (hv' j))
  choose T hTd hTs hTv using key
  have hN0 : Ideal.absNorm 𝔟 ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using hb
  have hNb : ((Ideal.absNorm 𝔟 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hterm : ∀ (p : Σ j, (Fin (r j) → ℕ)) (s : ℂ),
      (classWeight (Ideal.absNorm 𝔠) 𝔠 (e p).1 : ℂ) * ((Ideal.absNorm (e p).1 : ℕ) : ℂ) ^ (-s) =
        ((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s * (((coneWeight (Ideal.absNorm 𝔠) (𝔠 * 𝔟) (y p.1) (v p.1) p.2 : ℚ) : ℂ) *
          coneTerm (fun (σ : F →+* ℝ) i => σ (v p.1 i : F)) (fun σ => σ (y p.1 : F)) s p.2) := by
    intro p s
    have h1 : classWeight (Ideal.absNorm 𝔠) 𝔠 (e p).1 = coneWeight (Ideal.absNorm 𝔠) (𝔠 * 𝔟) (y p.1) (v p.1) p.2 := by
      have hI : (e p).1 ≤ 𝔠 ↔ conePt (y p.1) (v p.1) p.2 ∈ 𝔠 * 𝔟 := le_iff_mem_mul_of_span hb (he p)
      simp only [classWeight, coneWeight]
      by_cases h : (e p).1 ≤ 𝔠
      · rw [if_pos h, if_pos (hI.1 h)]
      · rw [if_neg h, if_neg fun h' => h (hI.2 h')]
    have h2 := he p
    have h3 : Ideal.absNorm (Ideal.span {conePt (y p.1) (v p.1) p.2}) = Ideal.absNorm (e p).1 * Ideal.absNorm 𝔟 := by
      rw [← map_mul, h2, conePt]
    have hne : ((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hNb]
    rw [coneTerm_eq_absNorm_cpow (hy p.1).2 (fun i => (hv p.1 i).2), h1, h3, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, Complex.cpow_neg ((Ideal.absNorm 𝔟 : ℕ) : ℂ) s]
    field_simp
  refine ⟨fun s => ((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s * ∑ j, T j s, ?_, ?_, ?_⟩
  · exact (differentiable_id.const_cpow (Or.inl hNb)).mul (Differentiable.fun_sum fun j _ => hTd j)
  · intro s hs
    rw [← e.hasSum_iff]
    beta_reduce
    rw [Finset.mul_sum]
    have h1 : ∀ j, HasSum (fun m => ((fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} =>
        (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) ∘ e) ⟨j, m⟩)
        (((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s * T j s) := fun j => by
      have e1 := funext fun m => hterm ⟨j, m⟩ s
      simp only [Function.comp]
      rw [e1]
      exact (hTs j s hs).mul_left _
    refine HasSum.sigma_of_hasSum (hasSum_fintype _) h1 (Summable.of_norm ?_)
    exact (summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun j => (h1 j).summable.norm, Summable.of_finite⟩
  · intro k hk
    obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    have hs : (1 - ((p + 1 : ℕ) : ℂ)) = -(p : ℂ) := by push_cast; ring
    have hq : ∀ j, ∃ q : ℚ, T j (-(p : ℂ)) = (q : ℂ) := fun j => hTv j p fun m => by
      refine ⟨((Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) : ℕ) : ℚ) ^ p, ?_⟩
      have h := prod_real_embeddings_eq_absNorm (conePt (y j) (v j) m)
        (totPos_conePt (hy j).2 (fun i => (hv j i).2) m)
      simp only [← embedding_conePt]
      rw [Finset.prod_pow, h]
      push_cast
      rfl
    choose q hq using hq
    refine ⟨((Ideal.absNorm 𝔟 : ℚ) ^ p)⁻¹ * ∑ j, q j, ?_⟩
    simp only [hs, hq]
    rw [Complex.cpow_neg, Complex.cpow_natCast]
    push_cast
    rfl
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
