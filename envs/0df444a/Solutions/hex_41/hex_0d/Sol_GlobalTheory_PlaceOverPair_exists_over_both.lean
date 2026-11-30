-- Prove2me | solution 1 for GlobalTheory.PlaceOverPair.exists_over_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:46:21.606139+00:00
-- url     : https://prove2.me/submissions/7c977c3a-c036-4a97-8532-59474d3e473c

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_d8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix
import Theorems.hex_f3.hex_85.Thm_GlobalTheory_PlaceOverPair_under_smul_of_fix
import Theorems.hex_32.hex_aa.Thm_GlobalTheory_PlaceOverPair_exists_over
import Theorems.hex_76.hex_0f.Thm_GlobalTheory_PlaceOverPair_exists_smul_eq
import Theorems.hex_3a.hex_77.Thm_GlobalTheory_PlaceOverPair_sqrt_sq
import Theorems.hex_71.hex_26.Thm_GlobalTheory_PlaceOverPair_conj_sqrt
import Theorems.hex_90.hex_18.Thm_GlobalTheory_PlaceOverPair_fix_of_sqrt
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_25.hex_6a.Thm_Formalism_FrobeniusOrbits_conjE_mem_hostF_iff
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_b2.Thm_Formalism_HC_HostAx_conjE_mem_hostF_iff
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host Formalism.FrobeniusOrbits
open scoped Pointwise
open GlobalTheory GlobalTheory.PlaceOverPair
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.PlaceOverPair
theorem _root_.solution {p : ℕ} (hp : p.Prime) (𝔭 : HeightOneSpectrum (𝓞 H.K)) (h𝔭 : (p : 𝓞 H.K) ∈ 𝔭.asIdeal)
    (v : HeightOneSpectrum (𝓞 H.F)) (hv : (p : 𝓞 H.F) ∈ v.asIdeal) :
    ∃ w : HeightOneSpectrum (𝓞 H.E), w.under (𝓞 H.F) = v ∧ w.under (𝓞 H.K) = 𝔭 := by
  haveI := H.hostE_isGalois
  obtain ⟨w, rfl⟩ := exists_over (E := H.E) v
  obtain ⟨u, rfl⟩ := exists_over (E := H.E) 𝔭
  have hu : (p : 𝓞 H.E) ∈ u.asIdeal := by
    have : algebraMap (𝓞 H.K) (𝓞 H.E) (p : 𝓞 H.K) ∈ u.asIdeal := h𝔭
    rwa [map_natCast] at this
  have hw : (p : 𝓞 H.E) ∈ w.asIdeal := by
    have : algebraMap (𝓞 H.F) (𝓞 H.E) (p : 𝓞 H.F) ∈ w.asIdeal := hv
    rwa [map_natCast] at this
  haveI := u.isPrime
  haveI := w.isPrime
  obtain ⟨σ, hσ⟩ := exists_smul_eq hp u.asIdeal w.asIdeal hu hw
  have hs : σ H.sqrtMinusD = H.sqrtMinusD ∨ σ H.sqrtMinusD = -H.sqrtMinusD := by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [← map_pow, sqrt_sq, map_neg, map_natCast]
  rcases hs with hs | hs
  · refine ⟨w, rfl, HeightOneSpectrum.ext ?_⟩
    show w.asIdeal.under _ = u.asIdeal.under _
    rw [← hσ]
    exact under_smul_of_fix σ (fix_of_sqrt H σ hs) _
  · have hne : H.conj • w.asIdeal ≠ ⊥ := by
      intro h
      apply w.ne_bot
      rw [← inv_smul_smul H.conj w.asIdeal, h, Ideal.smul_bot]
    refine ⟨⟨H.conj • w.asIdeal, inferInstance, hne⟩, HeightOneSpectrum.ext ?_, HeightOneSpectrum.ext ?_⟩
    · exact under_smul_of_fix H.conj (fun x => (H.conjE_mem_hostF_iff _).1 x.2) _
    · show (H.conj • w.asIdeal).under _ = u.asIdeal.under _
      rw [← hσ, smul_smul]
      refine under_smul_of_fix _ (fix_of_sqrt H _ ?_) _
      rw [AlgEquiv.mul_apply, hs, map_neg, conj_sqrt, neg_neg]
end GlobalTheory.PlaceOverPair
