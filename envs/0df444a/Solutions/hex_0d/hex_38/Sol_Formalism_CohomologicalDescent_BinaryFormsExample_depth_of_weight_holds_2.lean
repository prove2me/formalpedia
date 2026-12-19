-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_of_weight_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T06:58:03.756641+00:00
-- url     : https://prove2.me/submissions/dc14f87b-6134-4707-ac2f-7a3bb9815d36

import Mathlib
import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_51.hex_fa.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_span_holds
import Theorems.hex_1d.hex_0e.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_mem_eigen_piece_of_mem_iSup
import Theorems.hex_a0.hex_89.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_natCast_sub_injective
import Theorems.hex_c5.hex_9f.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_range_symMap_le_eigenspace
import Theorems.hex_f8.hex_51.Thm_Formalism_CohomologicalDescent_Symmetrization_mem_weightSpace_iff_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : DepthOfWeight := by
  intro k V P R _ _ _ _ _ _ _ _ S w n hw hgen ν v hv hsum
  have htop := (depth_span_holds k V P R S).2.2.2.2.2.2 hgen
  refine mem_eigen_piece_of_mem_iSup (O := k) (∑ α : P, S.E (Sum.inl α) (Sum.inl α)) (fun n' : ℕ => (Fintype.card P : k) * S.w - (n' : k))
    (natCast_sub_injective _) (fun n' => LinearMap.range (S.mu n')) (fun n' x hx => range_symMap_le_eigenspace S n' x hx) n v
    (by rw [htop]; trivial) ?_
  rw [Module.End.mem_eigenspace_iff, LinearMap.sum_apply,
    Finset.sum_congr rfl fun α _ => (mem_weightSpace_iff_alt S ν v).1 hv (Sum.inl α), ← Finset.sum_smul]
  congr 1
  rw [hw]
  have := congrArg (Int.cast : ℤ → k) hsum
  push_cast at this
  linear_combination this
end Formalism.CohomologicalDescent.BinaryFormsExample
