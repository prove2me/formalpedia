-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.DetB.herm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:17:52.058223+00:00
-- url     : https://prove2.me/submissions/5da5431c-ccc6-4aef-9968-09612ebb1fa5

import Definitions.hex_40.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_LinIndToLp
import Definitions.hex_ea.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HermitianLiftIdentities
import Theorems.hex_05.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_DetB_entry_le_gN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.DetB
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Xi.DetB
theorem _root_.solution {k r : ℕ} (H h : Mat k r) (v w : Fin (2 * r + k + 1) → ℂ) :
    ‖herm H (h *ᵥ v) w‖ ≤ cst H v w * gN h := by
  have hb := entry_le_gN h
  unfold herm cst
  calc ‖star w ⬝ᵥ (H *ᵥ (h *ᵥ v))‖ = ‖∑ i, ∑ m, ∑ j, star (w i) * (H i m * (h m j * v j))‖ := by
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    _ ≤ ∑ i, ∑ m, ∑ j, ‖star (w i) * (H i m * (h m j * v j))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun m _ => norm_sum_le _ _))
    _ ≤ ∑ i, ∑ m, ∑ j, ‖w i‖ * ‖H i m‖ * ‖v j‖ * gN h := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, norm_mul, norm_star]
        calc ‖w i‖ * (‖H i m‖ * (‖h m j‖ * ‖v j‖)) = (‖w i‖ * ‖H i m‖ * ‖v j‖) * ‖h m j‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hb m j) (by positivity)
    _ = (∑ i, ∑ m, ∑ j, ‖w i‖ * ‖H i m‖ * ‖v j‖) * gN h := by simp only [Finset.sum_mul]
end ReciprocityTheory.ChartRestriction.DS.Xi.DetB
