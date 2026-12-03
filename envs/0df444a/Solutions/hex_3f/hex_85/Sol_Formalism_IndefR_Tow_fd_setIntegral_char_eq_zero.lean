-- Prove2me | solution 1 for Formalism.IndefR.Tow.fd_setIntegral_char_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:30:16.482384+00:00
-- url     : https://prove2.me/submissions/42261d3d-5828-40ee-a116-387c1d511312

import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Theorems.hex_5b.hex_55.Thm_Formalism_IndefR_Tow_fd_setIntegral_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Tow
variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V]
  [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {Λ : AddSubgroup V} [Countable Λ] {𝓕 : Set V}
namespace Formalism.IndefR.Tow
theorem _root_.solution (h𝓕 : IsAddFundamentalDomain Λ 𝓕 μ) {χ : V → ℂ}
    (hmul : ∀ x y, χ (x + y) = χ x * χ y) (hΛ : ∀ g ∈ Λ, χ g = 1) {a : V} (ha : χ a ≠ 1) :
    ∫ x in 𝓕, χ x ∂μ = 0 := by
  have hper : ∀ g ∈ Λ, ∀ x, χ (g + x) = χ x := fun g hg x => by rw [hmul, hΛ g hg, one_mul]
  have h := fd_setIntegral_add h𝓕 hper a
  simp_rw [hmul] at h
  rw [integral_mul_const] at h
  have : (∫ x in 𝓕, χ x ∂μ) * (χ a - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.1 this with h0 | h0
  · exact h0
  · exact absurd (sub_eq_zero.1 h0) ha
end Formalism.IndefR.Tow
