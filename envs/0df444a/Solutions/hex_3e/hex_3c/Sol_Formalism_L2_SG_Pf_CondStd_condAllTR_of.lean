-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CondStd.condAllTR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:26.30847+00:00
-- url     : https://prove2.me/submissions/16c43c98-09f9-43a9-9a98-10f0a6b1b8f0

import Mathlib
import Definitions.hex_20.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_StdChar
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Theorems.hex_58.hex_03.Thm_Formalism_L2_SG_Pf_CondStd_fin_approx
import Theorems.hex_b1.hex_8e.Thm_Formalism_L2_SG_Pf_CondStd_eq_psiStd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_79.hex_27.Thm_Formalism_L2_SG_Pf_StdChar_psiFin_alg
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
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CondStd
open Formalism.L2.SG.Pf.StdChar
namespace Formalism.L2.SG.Pf.CondStd
theorem _root_.solution (hL : LocTrDual) (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (ψ : AddChar (AF F) ℂ) (h1 : IsCharAF F ψ) (h2 : Formalism.L2.SG.LocVol.IsStdChar ψ)
    (v : HeightOneSpectrum (𝓞 F)) (x : Fv F v) :
    (∀ y ∈ v.adicCompletionIntegers F, psiV F ψ v (x * y) = 1) ↔
      Formalism.L2.SG.LocVol.dV v * x ∈ v.adicCompletionIntegers F := by

  have htr : ∀ q : F, trR F q = ((Algebra.trace ℚ F q : ℚ) : ℝ) := by
    intro q
    have hsum : ((Algebra.trace ℚ F q : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ q := by
      have h : algebraMap ℚ ℂ (Algebra.trace ℚ F q) = ∑ σ : F →ₐ[ℚ] ℂ, σ q := by
        first
          | exact trace_eq_sum_embeddings ℂ (x := q)
          | exact trace_eq_sum_embeddings (E := ℂ) (x := q)
          | exact trace_eq_sum_embeddings ℂ q
          | exact trace_eq_sum_embeddings (L := F) ℂ
      rw [← h]
      first
        | rfl
        | (simp; done)
        | exact (eq_ratCast _ _).symm
    have hbij : Function.Bijective (fun w : InfinitePlace F => w.embedding.toRatAlgHom) := by
      constructor
      · intro w w' h
        have h' : w.embedding = w'.embedding := by
          ext z
          exact DFunLike.congr_fun h z
        rw [← InfinitePlace.mk_embedding w, ← InfinitePlace.mk_embedding w', h']
      · intro σ
        refine ⟨InfinitePlace.mk σ.toRingHom, ?_⟩
        have hr : ComplexEmbedding.IsReal (InfinitePlace.mk σ.toRingHom).embedding :=
          InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal _)
        have he : (InfinitePlace.mk σ.toRingHom).embedding = σ.toRingHom := by
          rcases InfinitePlace.embedding_mk_eq σ.toRingHom with h | h
          · exact h
          · rw [h] at hr ⊢
            have h2 : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ.toRingHom) =
                ComplexEmbedding.conjugate σ.toRingHom := hr
            first
              | exact ComplexEmbedding.isReal_conjugate_iff.mp hr
              | (simp only [ComplexEmbedding.conjugate, star_star] at h2; exact h2.symm)
              | (rw [star_star] at h2; exact h2.symm)
              | (have h3 : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ.toRingHom) =
                    σ.toRingHom := RingHom.ext fun z => by simp [ComplexEmbedding.conjugate_coe_eq]
                 rw [h3] at h2
                 exact h2.symm)
        apply AlgHom.ext
        intro z
        show (InfinitePlace.mk σ.toRingHom).embedding z = σ z
        rw [he]
        rfl
    have hs : ∑ w : InfinitePlace F, w.embedding q = ∑ σ : F →ₐ[ℚ] ℂ, σ q :=
      Fintype.sum_bijective _ hbij _ _ (fun w => rfl)
    have hre : trR F q = (∑ w : InfinitePlace F, w.embedding q).re := by
      rw [Complex.re_sum]
      rfl
    rw [hre, hs, ← hsum]
    first
      | simp
      | exact Complex.ratCast_re _
  have hψ : ∀ z, ψ z = psiStd F z := fun z => eq_psiStd ψ h1 h2 z
  have hV : ∀ y : Fv F v, psiV F ψ v y = psiFin F (singleV F v y) := by
    intro y
    show ψ (pairA F 0 (singleV F v y)) = _
    rw [hψ]
    show psiA F 0 * psiFin F (singleV F v y) = _
    rw [psiA_zero, one_mul]
  have hint : ∀ c ∈ Formalism.UG.intAd F, psiFin F c = 1 := by
    intro c hc
    show ((AddCircle.toCircle (-((exists_psiF F).choose c)) : Circle) : ℂ) = 1
    rw [(exists_psiF F).choose_spec.1 c hc, neg_zero]
    first
      | simp
      | rw [AddCircle.toCircle_zero, Circle.coe_one]
  have hshift : ∀ (s : Af F) (q : F), s - algebraMap F (Af F) q ∈ Formalism.UG.intAd F →
      psiFin F s = Complex.exp (-(2 * Real.pi * Complex.I * ((trR F q : ℝ) : ℂ))) := by
    intro s q hq
    rw [← sub_add_cancel s (algebraMap F (Af F) q), psiFin_add, hint _ hq, one_mul, psiFin_alg]
  have hexp : ∀ t : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ))) = 1 ↔ ∃ n : ℤ, t = n := by
    intro t
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        first
          | exact Complex.two_pi_I_ne_zero
          | simp [Real.pi_ne_zero]
      have ht : (t : ℂ) = ((-n : ℤ) : ℂ) := by
        apply mul_left_cancel₀ h2pi
        push_cast
        linear_combination -hn
      exact_mod_cast ht
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by push_cast; ring⟩
  constructor
  · intro hall
    apply (hL F v x).mp
    intro y hy q hq
    have h := hall y hy
    rw [hV, hshift _ q hq, hexp] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    rw [htr] at hn
    exact_mod_cast hn
  · intro hd y hy
    rw [hV]
    obtain ⟨q, hq⟩ := fin_approx (singleV F v (x * y))
    rw [hshift _ q hq, hexp]
    obtain ⟨n, hn⟩ := (hL F v x).mpr hd y hy q hq
    exact ⟨n, by rw [htr, hn]; norm_cast⟩
end Formalism.L2.SG.Pf.CondStd
