-- Prove2me | solution 1 for Formalism.IndefR.Cx.eq_zero_of_mem_range_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:34:12.866745+00:00
-- url     : https://prove2.me/submissions/4bb92b0d-77f3-4c40-beeb-64747ca2ad8e

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.IndefR.Cx
theorem _root_.solution {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (T : E →ₗ[ℂ] F) {w : E}
    (hw : w ∈ LinearMap.range (LinearMap.adjoint T)) (h : T w = 0) : w = 0 := by
  obtain ⟨z, rfl⟩ := hw
  have : ⟪LinearMap.adjoint T z, LinearMap.adjoint T z⟫_ℂ = 0 := by
    rw [LinearMap.adjoint_inner_left, h, inner_zero_right]
  exact inner_self_eq_zero.1 this
end Formalism.IndefR.Cx
