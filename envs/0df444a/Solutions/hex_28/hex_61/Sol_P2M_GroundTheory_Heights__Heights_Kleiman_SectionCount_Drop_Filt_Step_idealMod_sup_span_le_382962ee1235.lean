-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_idealMod_sup_span_le_382962ee1235
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:40:49.269942+00:00
-- url     : https://prove2.me/submissions/cb808f42-2f42-4957-9865-0f1913353bdc

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
theorem _root_.solution {J₁ : Ideal (Poly S N)}
    (hJ : ∀ f ∈ J₁, ∀ d : ℕ, homogeneousComponent d f ∈ J₁) {g : Poly S N} {e : ℕ}
    (hg : g.IsHomogeneous e) (I : Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1) :
    idealMod (J₁ ⊔ Ideal.span {g}) I ≤
      idealMod J₁ I ⊔ Submodule.span (chartRing S x I) {aeval x g / x i ^ e} := by
  classical
  have hxi : x i ≠ 0 := (mem_support x).mp (I.2.2 hi)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, s, d, hf, hs, hfd, hsd, rfl⟩
  have hs0 := eval_ne_zero_of_mem_monos I hs
  obtain ⟨j, hj, cg, hcg, hjc⟩ := Submodule.mem_sup.mp hf
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hcg
  have hf' : f = homogeneousComponent d j + homogeneousComponent d (c * g) := by
    rw [← map_add, hjc, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hfd),
      if_pos rfl]
  rw [SetLike.mem_coe, hf', map_add, add_div]
  refine Submodule.add_mem_sup (Submodule.subset_span ⟨_, s, d, hJ j hj d, hs,
    homogeneousComponent_isHomogeneous d j, hsd, rfl⟩) ?_
  rw [show c * g = ∑ k ∈ Finset.range (c.totalDegree + 1), homogeneousComponent k c * g by
    rw [← Finset.sum_mul, sum_homogeneousComponent], map_sum, map_sum, Finset.sum_div]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
    ((homogeneousComponent_isHomogeneous k c).mul hg))]
  split_ifs with hk
  · have hdeg : (homogeneousComponent k c * X i ^ e : Poly S N).IsHomogeneous d := by
      rw [hk]; exact (homogeneousComponent_isHomogeneous k c).mul (isHomogeneous_X_pow i e)
    refine Submodule.mem_span_singleton.mpr ⟨⟨_, _, s, d, hs, hdeg, hsd, rfl⟩, ?_⟩
    rw [chartRing_smul_def]
    simp only [map_mul, map_pow, aeval_X]
    field_simp
  · rw [map_zero, zero_div]; exact Submodule.zero_mem _
end GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
