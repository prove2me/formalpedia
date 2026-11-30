-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Ht.inv_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:58.29172+00:00
-- url     : https://prove2.me/submissions/f9b891b9-1096-49d4-8ed9-521198a1230d

import Mathlib
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff
import Theorems.hex_53.hex_ff.Thm_PositivityTheory_KB_MomentRationality_Ht_mul_diag_upper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {m : ℕ}
namespace PositivityTheory.KB.MomentRationality.Ht
theorem _root_.solution {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.BlockTriangular id) (hBA : B * A = 1) :
    B.BlockTriangular id ∧ ∀ i, B i i * A i i = 1 := by
  have : Invertible A := invertibleOfLeftInverse A B hBA
  have hB : A⁻¹ = B := Matrix.inv_eq_left_inv hBA
  have ht : B.BlockTriangular id := hB ▸ blockTriangular_inv_of_blockTriangular hA
  refine ⟨ht, fun i => ?_⟩
  rw [← mul_diag_upper ht hA, hBA, one_apply_eq]
end PositivityTheory.KB.MomentRationality.Ht
