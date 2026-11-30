-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_bound_of_iteratedFDeriv_eq_zero_af186c00be85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:01.010328+00:00
-- url     : https://prove2.me/submissions/1255a02a-9f66-4b91-898b-399ac606388b

import Mathlib
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
theorem _root_.solution {D : ℕ} {f : (Fin D → ℂ) → ℂ}
    {w₀ : Fin D → ℂ} (hf : AnalyticAt ℂ f w₀) (m : ℕ)
    (h0 : ∀ k < m, iteratedFDeriv ℂ k f w₀ = 0) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 w₀, ‖f w‖ ≤ C * ‖w - w₀‖ ^ m := by
  obtain ⟨p, r, hp⟩ := hf
  have hps : ∀ y, p.partialSum m y = 0 := by
    intro y
    refine Finset.sum_eq_zero fun k hk => ?_
    have h1 := hp.factorial_smul y k
    rw [h0 k (Finset.mem_range.mp hk)] at h1
    have h2 : (k.factorial : ℂ) • p k (fun _ => y) = 0 := by
      rw [Nat.cast_smul_eq_nsmul]; simpa using h1
    exact (smul_eq_zero.mp h2).resolve_left (by exact_mod_cast k.factorial_ne_zero)
  obtain ⟨C, hC⟩ := (hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow m).bound
  refine ⟨C, ?_⟩
  have ht : Tendsto (fun w => w - w₀) (𝓝 w₀) (𝓝 0) := by
    simpa using (tendsto_id.sub_const w₀ : Tendsto (fun w => w - w₀) (𝓝 w₀) (𝓝 (w₀ - w₀)))
  filter_upwards [ht.eventually hC] with w hw
  simpa [hps, norm_pow, norm_norm] using hw
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
