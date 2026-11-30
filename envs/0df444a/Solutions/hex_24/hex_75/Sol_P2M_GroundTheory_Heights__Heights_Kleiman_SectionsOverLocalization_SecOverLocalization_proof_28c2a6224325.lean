-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SecOverLocalization_proof_28c2a6224325
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:07.855163+00:00
-- url     : https://prove2.me/submissions/e30fa093-19ba-4112-86bd-d7ab1b62d377

import Mathlib
import Definitions.hex_32.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsMore
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Theorems.hex_e6.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_adjoin_of_isLocalization_90812ce5944c
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver chartRingOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SecOverLocalization
theorem _root_.solution : SecOverLocalization.Statement := by
  intro S _ K _ ι _ Ω _ _ y β S' _ _ _ _ M _
  classical
  apply le_antisymm
  · intro z hz
    simp only [secOver, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulRight_apply,
      Subalgebra.mem_toSubmodule] at hz

    have key : ∀ c : ∀ k, ι k, ∃ m ∈ M, ∀ _ : ∀ k, y ⟨k, c k⟩ ≠ 0,
        algebraMap S Ω m * (z * ∏ k, y ⟨k, c k⟩ ^ (-β k)) ∈ chartRingOver S y c := by
      intro c
      by_cases hc : ∀ k, y ⟨k, c k⟩ ≠ 0
      · obtain ⟨m, hm, h⟩ := exists_mul_mem_adjoin_of_isLocalization (S' := S') M _ (hz c hc)
        exact ⟨m, hm, fun _ => h⟩
      · exact ⟨1, M.one_mem, fun h => absurd h hc⟩
    choose m hm hmz using key
    set m₀ := ∏ c, m c with hm₀
    have hm₀M : m₀ ∈ M := prod_mem fun c _ => hm c

    have hmem : algebraMap S Ω m₀ * z ∈ secOver S y β := by
      simp only [secOver, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulRight_apply,
        Subalgebra.mem_toSubmodule]
      intro c hc
      have e : algebraMap S Ω m₀ * z * ∏ k, y ⟨k, c k⟩ ^ (-β k) =
          algebraMap S Ω (∏ c' ∈ Finset.univ.erase c, m c') *
            (algebraMap S Ω (m c) * (z * ∏ k, y ⟨k, c k⟩ ^ (-β k))) := by
        rw [hm₀, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c), map_mul]; ring
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (hmz c hc)

    obtain ⟨u, hu⟩ := IsLocalization.map_units S' (⟨m₀, hm₀M⟩ : M)
    have hz' : z = (↑u⁻¹ : S') • (algebraMap S Ω m₀ * z) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply S S' Ω, ← mul_assoc, ← map_mul]
      have : (↑u⁻¹ : S') * algebraMap S S' m₀ = 1 := by
        rw [show algebraMap S S' m₀ = (u : S') from hu.symm, Units.inv_mul]
      rw [this, map_one, one_mul]
    rw [hz']
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  · refine Submodule.span_le.mpr fun z hz => ?_
    simp only [SetLike.mem_coe, secOver, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulRight_apply,
      Subalgebra.mem_toSubmodule] at hz ⊢
    intro c hc
    have hle : chartRingOver S y c ≤ (chartRingOver S' y c).restrictScalars S :=
      Algebra.adjoin_le fun x hx => (Algebra.subset_adjoin hx : x ∈ Algebra.adjoin S' _)
    exact hle (hz c hc)
end SecOverLocalization
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
