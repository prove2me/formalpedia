-- Prove2me | solution 1 for GlobalTheory.LowHW.height_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:46:36.171155+00:00
-- url     : https://prove2.me/submissions/66fa5bdf-e817-4bd2-962a-340f27e5b6b7

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLowKOfLeLowKSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LowHW
theorem solution {n : ℕ} (c : Fin n → Fin n → ℕ) :
    ∑ i : Fin n, ((i : ℕ) : ℝ) * (∑ a, ∑ b, (c a b : ℝ) • Formalism.REAL.root a b) i
      = ∑ a, ∑ b, (c a b : ℝ) * (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) := by
  have hr : ∀ a b : Fin n, ∑ i : Fin n, ((i : ℕ) : ℝ) * Formalism.REAL.root a b i =
      ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) := by
    intro a b
    simp [Formalism.REAL.root, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hr a b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
