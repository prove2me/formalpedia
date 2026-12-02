-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_of_weight_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:36:28.260271+00:00
-- url     : https://prove2.me/submissions/a2192c5c-ad58-4b77-ba53-aec1c155a441

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_c5.hex_9f.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_range_symMap_le_eigenspace
import Theorems.hex_1d.hex_0e.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_mem_eigen_piece_of_mem_iSup
import Theorems.hex_51.hex_fa.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_span_holds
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

theorem solution : DepthOfWeight := by
  intro k V P R _ _ _ _ _ _ _ _ S w n hw hG ν v hv hsum
  have htop := (depth_span_holds k V P R S).2.2.2.2.2.2 hG
  refine mem_eigen_piece_of_mem_iSup (O := k) (∑ α : P, S.E (Sum.inl α) (Sum.inl α))
    (fun n' => (Fintype.card P : k) * S.w - (n' : k)) ?_ (fun n' => LinearMap.range (S.mu n'))
    (fun n' x hx => range_symMap_le_eigenspace S n' x hx) n v (by rw [htop]; exact Submodule.mem_top) ?_
  · intro a b h
    simp only [sub_right_inj] at h
    exact_mod_cast h
  · rw [Module.End.mem_eigenspace_iff, LinearMap.sum_apply]
    simp_rw [(Symmetrization.mem_weightSpace_iff_alt S ν v).mp hv]
    rw [← Finset.sum_smul]
    congr 1
    have h' := congrArg (fun t : ℤ => (t : k)) hsum
    push_cast at h'
    rw [hw]
    linear_combination h'

