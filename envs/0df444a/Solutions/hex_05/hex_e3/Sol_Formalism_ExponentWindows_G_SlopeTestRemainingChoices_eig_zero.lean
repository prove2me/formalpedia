-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.eig_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:55:28.486604+00:00
-- url     : https://prove2.me/submissions/fdc1680c-7dd3-4e8d-a393-f2a82499da35

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (T : Module.End LL W) (N : ℕ) (c : LL) (hT : T ^ N = 1) (hc : c ^ N ≠ 1) (y : W)
    (hy : c • T y = y) : y = 0 := by
  by_cases hc0 : c = 0
  · rw [← hy, hc0, zero_smul]
  have hTy : T y = c⁻¹ • y := by
    calc T y = c⁻¹ • (c • T y) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c⁻¹ • y := by rw [hy]
  have hk : ∀ k : ℕ, (T ^ k) y = (c⁻¹) ^ k • y := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ k ih =>
      calc (T ^ (k + 1)) y = T ((T ^ k) y) := by rw [pow_succ']; rfl
        _ = (c⁻¹) ^ (k + 1) • y := by rw [ih, map_smul, hTy, smul_smul, pow_succ]
  have h2 : (c⁻¹) ^ N • y = y := by rw [← hk N, hT]; rfl
  have h3 : ((c⁻¹) ^ N - 1) • y = 0 := by rw [sub_smul, one_smul, h2, sub_self]
  have hne : (c⁻¹) ^ N - 1 ≠ 0 := by
    rw [sub_ne_zero, inv_pow]
    intro h
    apply hc
    rw [← inv_inv (c ^ N), h, inv_one]
  exact (smul_eq_zero.mp h3).resolve_left hne
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
