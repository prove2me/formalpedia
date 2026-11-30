-- Prove2me | solution 1 for GlobalTheory.continuous_of_continuous_mul_left_adic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:32:53.715444+00:00
-- url     : https://prove2.me/submissions/2563f6d9-b1dd-4265-be8a-f3368a8d3b1a

import Mathlib
import Definitions.hex_91.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {O Γ : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O]
    (h : IsAdic (IsLocalRing.maximalIdeal O)) [TopologicalSpace Γ] {d : O} (hd : d ≠ 0)
    (f : Γ → O) (hf : Continuous fun g => d * f g) : Continuous f := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd hϖ
  rw [continuous_iff_continuousAt]
  intro g₀
  have h1 : Filter.Tendsto (fun g => (u * ϖ ^ m) * f g - (u * ϖ ^ m) * f g₀) (nhds g₀) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (hf.tendsto g₀)
  have h2 : Filter.Tendsto (fun g => f g - f g₀) (nhds g₀) (nhds 0) := by
    rw [h.hasBasis_nhds_zero.tendsto_right_iff] at h1 ⊢
    intro k _
    filter_upwards [h1 (k + m) trivial] with g hg
    simp only [SetLike.mem_coe, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hg ⊢
    rw [← mul_sub, pow_add, mul_assoc, Units.dvd_mul_left, mul_comm (ϖ ^ k)] at hg
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hϖ.ne_zero)).mp hg
  exact tendsto_sub_nhds_zero_iff.mp h2
end GlobalTheory
