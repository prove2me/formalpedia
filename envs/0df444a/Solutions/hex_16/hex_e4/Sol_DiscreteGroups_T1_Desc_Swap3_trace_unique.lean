-- Prove2me | solution 1 for DiscreteGroups.T1.Desc.Swap3.trace_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:42:22.831548+00:00
-- url     : https://prove2.me/submissions/bc4832b5-f6ba-4c86-abb0-8e400a9d3527

import Mathlib
import Definitions.hex_7f.hex_e6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUniqueMatrix
import Definitions.hex_e0.hex_d2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUnique
import Theorems.hex_f3.hex_54.Thm_DiscreteGroups_T1_Desc_TraceUniqueU3_trace_unique_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.Desc DiscreteGroups.T1.Desc.Swap3
open DiscreteGroups.T1.Desc.TraceUniqueU3
namespace DiscreteGroups.T1.Desc.Swap3
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (g : Module.End ℂ V →ₗ[ℂ] ℂ) (hg : ∀ a b, g (a * b) = g (b * a)) :
    ∃ c : ℂ, ∀ z, g z = c * LinearMap.trace ℂ V z := by
  let b := Module.finBasis ℂ V
  let e := LinearMap.toMatrixAlgEquiv b
  let g' : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ →ₗ[ℂ] ℂ :=
    g.comp e.symm.toLinearMap
  obtain ⟨c, hc⟩ := trace_unique_matrix g' fun A B => by
    simp only [g', LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
    exact hg _ _
  refine ⟨c, fun z => ?_⟩
  have := hc (e z)
  simp only [g', LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] at this
  rw [this, LinearMap.trace_eq_matrix_trace ℂ b]
  rfl
end DiscreteGroups.T1.Desc.Swap3
