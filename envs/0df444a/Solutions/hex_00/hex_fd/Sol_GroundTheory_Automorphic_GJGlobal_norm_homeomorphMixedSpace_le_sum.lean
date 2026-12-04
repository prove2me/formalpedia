-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.norm_homeomorphMixedSpace_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:16:02.806757+00:00
-- url     : https://prove2.me/submissions/90c61386-5bd9-4ac9-92e8-cde832197c68

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_homeomorphMixedSpace_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (x : InfiniteAdeleRing K) :
    ‖homeomorphMixedSpace K x‖ ≤ ∑ w, ‖x w‖ := by
  rw [homeomorphMixedSpace_apply, InfiniteAdeleRing.ringEquiv_mixedSpace_apply, Prod.norm_def]
  have hs : ∀ w, ‖x w‖ ≤ ∑ w, ‖x w‖ := fun w =>
    Finset.single_le_sum (f := fun w => ‖x w‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
  have h0 : 0 ≤ ∑ w, ‖x w‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine max_le ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg h0).2 fun v => ?_
    rw [(InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).norm_map_of_map_zero
      (map_zero _)]
    exact hs v
  · refine (pi_norm_le_iff_of_nonneg h0).2 fun v => ?_
    rw [(InfinitePlace.Completion.isometry_extensionEmbedding v.1).norm_map_of_map_zero
      (map_zero _)]
    exact hs v
end GroundTheory.Automorphic.GJGlobal
