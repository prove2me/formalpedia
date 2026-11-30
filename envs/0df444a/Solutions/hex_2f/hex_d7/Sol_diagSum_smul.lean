-- Prove2me | solution 1 for diagSum_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:38:44.541137+00:00
-- url     : https://prove2.me/submissions/7ec55647-78d9-49e3-bfce-b22963126617

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (c : ℝ) (hc : 0 ≤ c) (A : E →L[ℂ] E) {n : ℕ} (v : Fin n → E) :
    diagSum ((c : ℂ) • A) v = ENNReal.ofReal c * diagSum A v := by
  unfold diagSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ENNReal.ofReal_mul hc]
  congr 1
  simp
