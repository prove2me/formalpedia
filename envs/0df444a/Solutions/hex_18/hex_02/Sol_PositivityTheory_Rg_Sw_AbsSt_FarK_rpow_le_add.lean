-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.FarK.rpow_le_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:06:50.036664+00:00
-- url     : https://prove2.me/submissions/64ad5dd9-4411-4b2c-8635-705326971c27

import Mathlib
import Definitions.hex_ee.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousSecondCayleyBlockMap
import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightC
import Definitions.hex_92.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RpowLeAdd
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.FarK
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Far
variable {m n : ℕ} {ε : Fin m → Bool} {c t : ℝ} {p q : ℕ} {e : ℤ} {sL : PX m n →ₗ[ℂ] (GR n → ℂ)}
  {ρ : GR n → PX m n →ₗ[ℂ] PX m n}
namespace PositivityTheory.Rg.Sw.AbsSt.FarK
theorem _root_.solution {a x₁ x₂ s : ℝ} (ha : 0 < a) (h₁ : x₁ ≤ s) (h₂ : s ≤ x₂) : a ^ s ≤ a ^ x₁ + a ^ x₂ := by
  rcases le_total 1 a with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h₂
    have := Real.rpow_nonneg ha.le x₁
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge ha h h₁
    have := Real.rpow_nonneg ha.le x₂
    linarith
end PositivityTheory.Rg.Sw.AbsSt.FarK
