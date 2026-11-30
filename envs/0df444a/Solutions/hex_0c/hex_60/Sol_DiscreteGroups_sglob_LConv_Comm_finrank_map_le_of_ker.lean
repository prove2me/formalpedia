-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.Comm.finrank_map_le_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:33:47.551036+00:00
-- url     : https://prove2.me/submissions/5b48d7e3-6f00-47b8-9bb0-767ba663a1e1

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Theorems.hex_39.hex_da.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_map_add_inf_ker
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
variable {K M N N' : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N']
namespace DiscreteGroups.sglob.LConv.Comm
theorem _root_.solution (P : Submodule K M) (f : M →ₗ[K] N) (g : M →ₗ[K] N')
    (h : ∀ x ∈ P, g x = 0 → f x = 0) : finrank K (P.map f) ≤ finrank K (P.map g) := by
  have hf := finrank_map_add_inf_ker P f
  have hg := finrank_map_add_inf_ker P g
  have : finrank K (P ⊓ LinearMap.ker g : Submodule K M) ≤
      finrank K (P ⊓ LinearMap.ker f : Submodule K M) := by
    apply Submodule.finrank_mono
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    exact Submodule.mem_inf.2 ⟨hx1, LinearMap.mem_ker.2 (h x hx1 (LinearMap.mem_ker.1 hx2))⟩
  omega
end DiscreteGroups.sglob.LConv.Comm
