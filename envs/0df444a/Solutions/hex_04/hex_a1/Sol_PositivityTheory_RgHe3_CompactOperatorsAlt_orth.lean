-- Prove2me | solution 1 for PositivityTheory.RgHe3.CompactOperatorsAlt.orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:01:23.289626+00:00
-- url     : https://prove2.me/submissions/098214bf-366e-49ac-bdcf-180ffac74b17

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CompactOperatorsAlt
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace PositivityTheory.RgHe3.CompactOperatorsAlt
theorem _root_.solution {A P : Module.End ℂ M} (hA : ∀ x y : M, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (hP : Commute A P) {y z : M} {α β : ℂ}
    (hy : A y = α • y) (hz : A z = β • z) (hαβ : α ≠ β) : ⟪y, P z⟫_ℂ = 0 := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hα : (starRingEnd ℂ) α = α := by
    have h := hA y y
    rw [hy, inner_smul_left, inner_smul_right] at h
    exact mul_right_cancel₀ (inner_self_ne_zero.2 hy0) h
  have h := hA y (P z)
  rw [hy, inner_smul_left, hα] at h
  have h2 : A (P z) = β • P z := by rw [← Module.End.mul_apply, hP.eq, Module.End.mul_apply, hz, map_smul]
  rw [h2, inner_smul_right] at h
  exact (mul_eq_mul_right_iff.1 h).resolve_left hαβ
end PositivityTheory.RgHe3.CompactOperatorsAlt
