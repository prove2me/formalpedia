-- Prove2me | solution 1 for FD1D.V5.Transport.sqrt_expect_add_sqrt_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:34:15.294073+00:00
-- url     : https://prove2.me/submissions/5b3051ef-655a-4ead-910b-a4d5b8d8d2ed

import Definitions.hex_66.hex_7b.Def_FD1D_V5_QuantileSquared
import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Theorems.hex_f4.hex_79.Thm_FD1D_FiniteLaw_expect_add
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_57.hex_88.Thm_FD1D_FiniteLaw_expect_const_mul
import Theorems.hex_95.hex_75.Thm_FD1D_FiniteLaw_expect_le_sqrt_expect_sq
import Theorems.hex_02.hex_cf.Thm_FD1D_FiniteLaw_expect_nonneg
attribute [local simp] FD1D.FiniteLaw.expect_const



set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    {Omega : Type*} [Fintype Omega]
    (mu : FiniteLaw Omega) (w : ℝ) (hw : 0 ≤ w)
    (H : Omega → ℝ) (hH : ∀ omega, 0 ≤ H omega) :
    Real.sqrt (mu.expect (fun omega =>
        (w + Real.sqrt (H omega)) ^ 2)) ≤
      w + Real.sqrt (mu.expect H) := by
  let EH : ℝ := mu.expect H
  have hEH : 0 ≤ EH := mu.expect_nonneg hH
  have hsqrtMean :
      mu.expect (fun omega => Real.sqrt (H omega)) ≤
        Real.sqrt EH := by
    apply mu.expect_le_sqrt_expect_sq
    · exact fun _ => Real.sqrt_nonneg _
    · exact hH
    · intro omega
      exact (Real.sq_sqrt (hH omega)).le
  have hexpand :
      mu.expect (fun omega => (w + Real.sqrt (H omega)) ^ 2) =
        w ^ 2 +
          2 * w * mu.expect (fun omega => Real.sqrt (H omega)) +
          EH := by
    rw [show (fun omega => (w + Real.sqrt (H omega)) ^ 2) =
        fun omega =>
          w ^ 2 + 2 * w * Real.sqrt (H omega) + H omega by
      funext omega
      calc
        (w + Real.sqrt (H omega)) ^ 2 =
            w ^ 2 + 2 * w * Real.sqrt (H omega) +
              Real.sqrt (H omega) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hH omega)]]
    rw [mu.expect_add, mu.expect_add, mu.expect_const,
      mu.expect_const_mul]
  have hbound :
      mu.expect (fun omega => (w + Real.sqrt (H omega)) ^ 2) ≤
        (w + Real.sqrt EH) ^ 2 := by
    rw [hexpand]
    nlinarith [Real.sq_sqrt hEH]
  exact (Real.sqrt_le_iff).2
    ⟨add_nonneg hw (Real.sqrt_nonneg _), hbound⟩
end FD1D.V5.Transport
