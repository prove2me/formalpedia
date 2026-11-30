-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_u_hc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:43:45.370747+00:00
-- url     : https://prove2.me/submissions/7e93c183-d13e-4501-8b2a-e683b1a412bc

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k r N : ℕ) (δ : ℝ) (d : ℤ) (h0 : 1 / 2 ≤ δ) (h1 : δ ≤ (N : ℝ) - 1 / 2) (hd : δ = (d : ℝ) + 1 / 2) :
    IsHCParam (amp_u k r N δ) := by
  have hN : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hE : ∀ (i : ℕ) (hi : i < k), amp_u k r N δ ⟨i, hi⟩ =
      (((2 * r + k + 1 : ℕ) : ℝ) - 1) / 2 + (N : ℝ) * ((k : ℝ) - (i : ℝ)) + (if i = 1 then δ else 1 / 2) := by
    intro i hi
    rfl
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hab1 : a < b := hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    have hp := mul_nonneg hN0 (show (0 : ℝ) ≤ (b : ℝ) - a - 1 by linarith)
    rw [hE a ha, hE b hb]
    split_ifs <;> first | (exfalso; omega) | nlinarith
  · obtain ⟨i, hi⟩ := a
    rw [hE i hi]
    split_ifs
    · refine ⟨(r : ℤ) + (N : ℤ) * ((k : ℤ) - (i : ℤ)) + d + 1, ?_⟩
      rw [hd]
      push_cast
      ring
    · refine ⟨(r : ℤ) + (N : ℤ) * ((k : ℤ) - (i : ℤ)) + 1, ?_⟩
      push_cast
      ring
end Formalism.MainNotions.S.Inh
