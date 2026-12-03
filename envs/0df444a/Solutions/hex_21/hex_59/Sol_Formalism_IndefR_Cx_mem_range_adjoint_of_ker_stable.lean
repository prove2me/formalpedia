-- Prove2me | solution 1 for Formalism.IndefR.Cx.mem_range_adjoint_of_ker_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:32:29.678721+00:00
-- url     : https://prove2.me/submissions/2eb0f933-d4b3-45d9-9f28-26b6c5486768

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.L2.Indef
namespace Formalism.IndefR.Cx
theorem _root_.solution {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (Θ : E →ₗ[ℂ] F) (T T' : E →ₗ[ℂ] E) (hT' : T' = LinearMap.adjoint T)
    (hker : ∀ u, Θ u = 0 → Θ (T' u) = 0) {y : E} (hy : y ∈ LinearMap.range (LinearMap.adjoint Θ)) :
    T y ∈ LinearMap.range (LinearMap.adjoint Θ) := by
  obtain ⟨z, rfl⟩ := hy
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (LinearMap.adjoint Θ)), Submodule.mem_orthogonal]
  intro v hv
  have hΘv : Θ v = 0 := by
    have h := (Submodule.mem_orthogonal _ _).1 hv (LinearMap.adjoint Θ (Θ v)) ⟨Θ v, rfl⟩
    rw [LinearMap.adjoint_inner_left] at h
    exact inner_self_eq_zero.1 h
  rw [← LinearMap.adjoint_inner_left, ← hT', LinearMap.adjoint_inner_right, hker v hΘv, inner_zero_left]
end Formalism.IndefR.Cx
