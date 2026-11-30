-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.semi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:10:18.342996+00:00
-- url     : https://prove2.me/submissions/2aded33d-672e-4915-aa7c-20a7213e8640

import Definitions.hex_53.hex_79.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ExistsDensity
import Definitions.hex_10.hex_db.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_DenseC
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open MeasureTheory Filter Topology Set
open scoped SchwartzMap RealInnerProductSpace ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (g : 𝓢(V, ℂ)) (k j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : V → ℂ) (B : ℝ), u.HasTemperateGrowth → 0 ≤ B →
    (∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i u x‖ ≤ B * (1 + ‖x‖)) →
    SchwartzMap.seminorm ℂ k j (SchwartzMap.smulLeftCLM ℂ u g) ≤ B * C := by
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
    (SchwartzMap.seminorm ℂ k (j - i) g + SchwartzMap.seminorm ℂ (k + 1) (j - i) g), by positivity, fun u B hu hB h => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k j _ (by positivity) fun x => ?_
  rw [SchwartzMap.smulLeftCLM_apply hu]
  have h1 := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) hu.1 (g.smooth ⊤) x (n := j) (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h2 := h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) x
  have h3 := SchwartzMap.le_seminorm ℂ k (j - i) g x
  have h4 := SchwartzMap.le_seminorm ℂ (k + 1) (j - i) g x
  calc ‖x‖ ^ k * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i u x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖)
      ≤ ‖x‖ ^ k * ((j.choose i : ℝ) * (B * (1 + ‖x‖)) * ‖iteratedFDeriv ℝ (j - i) g x‖) := by gcongr
    _ = B * ((j.choose i : ℝ) * (‖x‖ ^ k * ‖iteratedFDeriv ℝ (j - i) g x‖ + ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (j - i) g x‖)) := by
        ring
    _ ≤ _ := by gcongr
end PositivityTheory.ThKG.Loc.Bump
