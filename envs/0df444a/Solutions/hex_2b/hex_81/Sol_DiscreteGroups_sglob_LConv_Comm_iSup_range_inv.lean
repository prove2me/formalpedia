-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.Comm.iSup_range_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:19:01.740651+00:00
-- url     : https://prove2.me/submissions/e79c283a-80f1-45de-9afb-84c953f6fa15

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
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
theorem _root_.solution {ι : Type*} (s : Finset ι) (b : ι → Module.End ℂ V) (x : Module.End ℂ V)
    (hx : ∀ i, x * b i = b i * x) :
    ∀ v ∈ (⨆ i ∈ s, LinearMap.range (b i)), x v ∈ (⨆ i ∈ s, LinearMap.range (b i)) := by
  have hle : (⨆ i ∈ s, LinearMap.range (b i)) ≤ (⨆ i ∈ s, LinearMap.range (b i)).comap x := by
    refine iSup₂_le fun i hi => ?_
    intro w hw
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 hw
    rw [Submodule.mem_comap]
    have e : x (b i z) = b i (x z) := LinearMap.congr_fun (hx i) z
    rw [e]
    exact (le_iSup₂ (f := fun i (_ : i ∈ s) => LinearMap.range (b i)) i hi)
      (LinearMap.mem_range_self _ _)
  intro v hv
  exact Submodule.mem_comap.1 (hle hv)
end DiscreteGroups.sglob.LConv.Comm
