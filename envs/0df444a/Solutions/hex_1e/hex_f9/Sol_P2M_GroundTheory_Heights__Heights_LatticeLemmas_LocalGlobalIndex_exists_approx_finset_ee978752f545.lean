-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_approx_finset_ee978752f545
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:31:13.284435+00:00
-- url     : https://prove2.me/submissions/ac0e3900-4bf9-4ea1-88fd-3523fc255fbf

import Mathlib
import Definitions.hex_1b.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsLocalGlobalIndex
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_c0.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalGlobalIndex
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_da.hex_9c.Thm_P2M_GroundTheory_Heights__Theta_Ex1GL_exists_approx_e7c15e6a86cd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField TensorProduct IsDedekindDomain Submodule
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.LatticeLemmas.LocalGlobalIndex
variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GroundTheory.Heights₂.Heights.LatticeLemmas.LocalGlobalIndex
theorem _root_.solution (T : Finset (HeightOneSpectrum (𝓞 K))) (N : 𝓞 K) (hN : N ≠ 0)
    (r : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K)
    (hr : ∀ v ∈ T, r v ∈ v.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, ∀ v ∈ T, ∃ o ∈ v.adicCompletionIntegers K,
      algebraMap K (v.adicCompletion K) (a : K) - r v =
        algebraMap K (v.adicCompletion K) (N : K) * o := by
  classical
  have h : ∀ v ∈ T, ∃ c : 𝓞 K, (∃ o ∈ v.adicCompletionIntegers K,
        algebraMap K (v.adicCompletion K) (c : K) - r v =
          algebraMap K (v.adicCompletion K) (N : K) * o) ∧
      ∀ u ∈ T, u ≠ v → ∃ o ∈ u.adicCompletionIntegers K,
        algebraMap K (u.adicCompletion K) (c : K) = algebraMap K (u.adicCompletion K) (N : K) * o :=
    fun v hv => Theta.Ex1GL.exists_approx v T N hN (hr v hv)
  choose! c hc hc' using h
  refine ⟨∑ w ∈ T, c w, fun v hv => ?_⟩
  obtain ⟨o, ho, hov⟩ := hc v hv
  have hw : ∀ w ∈ T.erase v, ∃ o ∈ v.adicCompletionIntegers K,
      algebraMap K (v.adicCompletion K) (c w : K) = algebraMap K (v.adicCompletion K) (N : K) * o :=
    fun w hw => hc' w (Finset.mem_of_mem_erase hw) v hv (Finset.ne_of_mem_erase hw).symm
  choose! o' ho' hov' using hw
  refine ⟨o + ∑ w ∈ T.erase v, o' w, add_mem ho (sum_mem fun w hw => ho' w hw), ?_⟩
  have e : ((∑ w ∈ T, c w : 𝓞 K) : K) = (c v : K) + ∑ w ∈ T.erase v, (c w : K) := by
    rw [← Finset.add_sum_erase T c hv]
    push_cast
    rfl
  rw [e, map_add, map_sum, Finset.sum_congr rfl hov', ← Finset.mul_sum, mul_add, ← hov]
  ring
end GroundTheory.Heights₂.Heights.LatticeLemmas.LocalGlobalIndex
