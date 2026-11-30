-- Prove2me | solution 1 for GlobalTheory.TorusFourier.countable_of_isAddFundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:37:40.758915+00:00
-- url     : https://prove2.me/submissions/cd29d532-4d6a-4df0-9be2-ee3bb758a89a

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
namespace GlobalTheory.TorusFourier
theorem _root_.solution {Γ : AddSubgroup W} {D : Set W}
    (hD : IsAddFundamentalDomain Γ D μ) (h0 : μ D ≠ 0) : Countable Γ := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := μ)
    (As := fun g : Γ => g +ᵥ D) (fun g => hD.nullMeasurableSet_vadd g) hD.aedisjoint
  have : {g : Γ | 0 < μ (g +ᵥ D)} = Set.univ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, measure_vadd]
    exact pos_iff_ne_zero.2 h0
  rw [this] at h
  exact Set.countable_univ_iff.1 h
end GlobalTheory.TorusFourier
