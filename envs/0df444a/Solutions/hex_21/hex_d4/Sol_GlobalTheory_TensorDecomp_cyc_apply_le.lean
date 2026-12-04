-- Prove2me | solution 1 for GlobalTheory.TensorDecomp.cyc_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:16:31.880006+00:00
-- url     : https://prove2.me/submissions/c5febe58-602d-4220-b23b-2856637c819b

import Mathlib
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
variable {ι : Type} {W : Type} [AddCommGroup W] [Module ℂ W] {G : ι → Type}
  (a : ∀ i, G i → Module.End ℂ W)
variable {a}
namespace GlobalTheory.TensorDecomp
theorem _root_.solution (hc : ∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g) {i j : ι} (hij : i ≠ j)
    {α : Module.End ℂ W} (hα : α ∈ alg a i) (w : W) : cyc a j (α w) ≤ (cyc a j w).map α := by
  intro v hv
  obtain ⟨β, hβ, rfl⟩ := mem_cyc.1 hv
  rw [Submodule.mem_map]
  refine ⟨β w, mem_cyc.2 ⟨β, hβ, rfl⟩, ?_⟩
  exact LinearMap.congr_fun (commute_alg hc hij hα hβ).eq w
end GlobalTheory.TensorDecomp
