-- Prove2me | solution 1 for GlobalTheory.Bergman.sum_norm_sq_eq_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:51:36.171403+00:00
-- url     : https://prove2.me/submissions/061d0ec9-3e7e-4fe1-92b3-547dcb16da21

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace GlobalTheory.Bergman
theorem _root_.solution [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis ι ℂ V) (e : OrthonormalBasis κ ℂ E) (l : V →ₗ[ℂ] E) :
    ∑ i, ‖l (b i)‖ ^ 2 = ∑ k, ‖LinearMap.adjoint l (e k)‖ ^ 2 := by
  have h1 : ∀ i, ‖l (b i)‖ ^ 2 = ∑ k, ‖⟪b i, LinearMap.adjoint l (e k)⟫_ℂ‖ ^ 2 := by
    intro i
    rw [← e.sum_sq_norm_inner_left]
    simp [LinearMap.adjoint_inner_right]
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => b.sum_sq_norm_inner_right _
end GlobalTheory.Bergman
