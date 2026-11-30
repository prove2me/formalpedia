-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.sum_comp_le_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:13:55.930205+00:00
-- url     : https://prove2.me/submissions/34c0afca-7750-446e-9dde-005efed6aeec

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_bd.hex_af.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_PadicValNatFactorialLeReal
import Theorems.hex_45.hex_fd.Thm_Formalism_WindowSums_arc_WindowSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
open Polynomial
namespace Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (A : Finset ℤ) (f : ℤ → ℤ) (hf : Set.InjOn f A)
    (lo : ℤ) (L D : ℕ) (hA : ∀ j ∈ A, lo ≤ f j ∧ f j < lo + L ∧ f j ≠ 0 ∧ |f j| ≤ D) :
    ((∑ j ∈ A, padicValInt ℓ (f j) : ℕ) : ℝ) ≤ (L : ℝ) / ((ℓ : ℝ) - 1) + Real.logb ℓ D := by
  have h := Finset.sum_image (f := padicValInt ℓ) hf
  rw [← h]
  apply Formalism.WindowSums.arc_WindowSum ℓ lo L D
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h1, h2, -, -⟩ := hA j hj
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  · intro ht
    obtain ⟨j, hj, hj0⟩ := Finset.mem_image.mp ht
    exact (hA j hj).2.2.1 hj0
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact (hA j hj).2.2.2
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
