-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.Comm.finrank_map_pre_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:27.542404+00:00
-- url     : https://prove2.me/submissions/b46001cb-0cf5-43e6-bd76-f5a626ace039

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Theorems.hex_42.hex_8f.Thm_DiscreteGroups_sglob_LConv_Comm_exists_post
import Theorems.hex_cc.hex_e9.Thm_DiscreteGroups_sglob_LConv_Comm_sub_finrank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace DiscreteGroups.sglob.LConv.Comm
theorem _root_.solution [FiniteDimensional ℂ V] (W : Submodule ℂ V) {ι : Type*}
    (a : ι → Module.End ℂ V) (h : ∀ i, ∀ v ∈ W, a i v ∈ W) :
    finrank ℂ ((Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range a))).map (pre W)) ≤
      finrank ℂ (Algebra.adjoin ℂ (Set.range (fun i => rs W (a i) (h i)))) := by
  rw [← sub_finrank]
  calc _ ≤ finrank ℂ ((Subalgebra.toSubmodule
          (Algebra.adjoin ℂ (Set.range (fun i => rs W (a i) (h i))))).map (post W)) := by
        apply Submodule.finrank_mono
        intro u hu
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hu
        obtain ⟨y, hy, e⟩ := exists_post W a h hx
        exact Submodule.mem_map.2 ⟨y, hy, e⟩
    _ ≤ _ := Submodule.finrank_map_le _ _
end DiscreteGroups.sglob.LConv.Comm
