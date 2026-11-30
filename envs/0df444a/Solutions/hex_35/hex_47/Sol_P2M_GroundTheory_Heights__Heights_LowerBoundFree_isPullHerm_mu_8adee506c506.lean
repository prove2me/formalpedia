-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_isPullHerm_mu_8adee506c506
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:42:17.258698+00:00
-- url     : https://prove2.me/submissions/28a9bf99-3869-43d3-8156-a98da64be167

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_7c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PfAtZero
import Definitions.hex_2a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagGrassPush
import Theorems.hex_ba.hex_50.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_linDeg_muForm_apply_cc44f5ac4add
import Theorems.hex_79.hex_13.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_linDeg_muForm_567c7d9e0957

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    IsPullHerm (grFlKappa Ψ N j hj hjN) (grFlV Ψ N j hj hjN)
      (fsHerm (plBlocks (Fintype.card Ψ) j (N - j)) (fun _ => -1)) (linLine Ψ N (muForm Ψ N j)) := by
  refine ⟨linDeg_muForm hj hjN, fun z => ?_⟩
  show refNorm (linDeg Ψ N (muForm Ψ N j)) z = refNorm (fun _ => (-1 : ℤ)) (fun p => z (grFlV Ψ N j hj hjN p))
  unfold refNorm
  rw [Fintype.prod_prod_type]
  refine (Equiv.prod_comp (Fintype.equivFin Ψ).symm _).symm.trans (Finset.prod_congr rfl fun t _ => ?_)
  have hlt : j - 1 < N - 1 := by omega
  rw [Fintype.prod_eq_single ⟨j - 1, hlt⟩ (fun i hi => by
    rw [linDeg_muForm_apply, if_neg (fun h => hi (Fin.ext (by simp; omega)))]
    simp)]
  rw [linDeg_muForm_apply, if_pos (by simp; omega)]
  congr 1
  exact (Equiv.sum_comp (plIncrEquiv (m := N - j) (N := N) (s := j - 1 + 1) (by omega) (by omega))
    (fun A => ‖z ⟨((Fintype.equivFin Ψ).symm t, ⟨j - 1, hlt⟩), A⟩‖ ^ 2)).symm
end GroundTheory.Heights₂.Heights.LowerBoundFree
