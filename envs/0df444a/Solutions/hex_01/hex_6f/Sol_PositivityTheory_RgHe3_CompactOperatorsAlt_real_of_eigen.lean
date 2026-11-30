-- Prove2me | solution 1 for PositivityTheory.RgHe3.CompactOperatorsAlt.real_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:13:05.213592+00:00
-- url     : https://prove2.me/submissions/2878b7dd-57bb-4509-ba86-e97e423114b2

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
theorem _root_.solution {A : Module.End ℂ M} (hA : ∀ x y : M, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) {y : M} {α : ℂ}
    (hy : A y = α • y) (hy0 : y ≠ 0) : ((α.re : ℝ) : ℂ) = α := by
  have h := hA y y
  rw [hy, inner_smul_left, inner_smul_right] at h
  have h2 := mul_right_cancel₀ (inner_self_ne_zero.2 hy0) h
  exact Complex.conj_eq_iff_re.1 h2
end PositivityTheory.RgHe3.CompactOperatorsAlt
