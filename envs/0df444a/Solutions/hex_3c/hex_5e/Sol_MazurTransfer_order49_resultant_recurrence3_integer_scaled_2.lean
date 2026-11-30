-- Prove2me | solution 1 for MazurTransfer.order49_resultant_recurrence3_integer_scaled_2
-- status  : ACCEPTED   (prove)
-- author  : @Vas
-- created : 2026-10-07T00:46:04.889156+00:00
-- url     : https://prove2.me/submissions/0f722be9-9d6e-49a2-a27e-366d7f0739f6

import Definitions.hex_26.hex_f6.Def_MazurTransfer_Order49Recurrence3IntegerArithmetic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Int.Basic
import Theorems.hex_74.hex_c1.Thm_MazurTransfer_order49_recurrence3_scaled2_block_0
import Theorems.hex_65.hex_bb.Thm_MazurTransfer_order49_recurrence3_scaled2_block_1
import Theorems.hex_f2.hex_b7.Thm_MazurTransfer_order49_recurrence3_scaled2_block_2
import Theorems.hex_f7.hex_aa.Thm_MazurTransfer_order49_recurrence3_scaled2_block_3
import Theorems.hex_c0.hex_23.Thm_MazurTransfer_order49_recurrence3_scaled2_block_4
import Theorems.hex_c1.hex_03.Thm_MazurTransfer_order49_recurrence3_scaled2_block_5
import Theorems.hex_93.hex_cd.Thm_MazurTransfer_order49_recurrence3_scaled2_block_6
import Theorems.hex_85.hex_23.Thm_MazurTransfer_order49_recurrence3_scaled2_block_7
import Theorems.hex_57.hex_5b.Thm_MazurTransfer_order49_recurrence3_scaled2_block_8
import Theorems.hex_93.hex_71.Thm_MazurTransfer_order49_recurrence3_scaled2_block_9
import Theorems.hex_f8.hex_29.Thm_MazurTransfer_order49_recurrence3_scaled2_block_10
import Theorems.hex_3a.hex_84.Thm_MazurTransfer_order49_recurrence3_scaled2_block_11
import Theorems.hex_7d.hex_7a.Thm_MazurTransfer_order49_recurrence3_scaled2_block_12
import Theorems.hex_43.hex_be.Thm_MazurTransfer_order49_recurrence3_scaled2_block_13
import Theorems.hex_30.hex_b0.Thm_MazurTransfer_order49_recurrence3_scaled2_block_14
import Theorems.hex_51.hex_a1.Thm_MazurTransfer_order49_recurrence3_scaled2_block_15
import Theorems.hex_dc.hex_bd.Thm_MazurTransfer_order49_recurrence3_scaled2_tail


namespace MazurTransfer.Order49Recurrence3Standalone
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI Codex
-/




section

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate
namespace IntegerDenseCertificate











/-- Compare dense lists in bounded chunks. -/
def chunkedEq (chunk : ℕ) : ℕ → List ℤ → List ℤ → Bool
  | 0, xs, ys => xs.isEmpty && ys.isEmpty
  | fuel + 1, xs, ys =>
      (xs.take chunk == ys.take chunk) &&
        chunkedEq chunk fuel (xs.drop chunk) (ys.drop chunk)

/-- A successful bounded chunk comparison proves ordinary list equality. -/
theorem eq_of_chunkedEq {chunk fuel : ℕ} {xs ys : List ℤ}
    (h : MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.chunkedEq chunk fuel xs ys = true) : xs = ys := by
  induction fuel generalizing xs ys with
  | zero =>
      cases xs <;> cases ys <;> simp_all [MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.chunkedEq]
  | succ fuel ih =>
      simp only [MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.chunkedEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [← List.take_append_drop chunk xs, ← List.take_append_drop chunk ys,
        h.1, ih h.2]










































































/-- The cleared quadratic scalar residual vanishes. -/
theorem scalar2_scaled_checked : MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scalar2ScaledLeft = MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scalar2ScaledRight := by
  have h0 := MazurTransfer.order49_recurrence3_scaled2_block_0
  have h1 := MazurTransfer.order49_recurrence3_scaled2_block_1
  have h2 := MazurTransfer.order49_recurrence3_scaled2_block_2
  have h3 := MazurTransfer.order49_recurrence3_scaled2_block_3
  have h4 := MazurTransfer.order49_recurrence3_scaled2_block_4
  have h5 := MazurTransfer.order49_recurrence3_scaled2_block_5
  have h6 := MazurTransfer.order49_recurrence3_scaled2_block_6
  have h7 := MazurTransfer.order49_recurrence3_scaled2_block_7
  have h8 := MazurTransfer.order49_recurrence3_scaled2_block_8
  have h9 := MazurTransfer.order49_recurrence3_scaled2_block_9
  have h10 := MazurTransfer.order49_recurrence3_scaled2_block_10
  have h11 := MazurTransfer.order49_recurrence3_scaled2_block_11
  have h12 := MazurTransfer.order49_recurrence3_scaled2_block_12
  have h13 := MazurTransfer.order49_recurrence3_scaled2_block_13
  have h14 := MazurTransfer.order49_recurrence3_scaled2_block_14
  have h15 := MazurTransfer.order49_recurrence3_scaled2_block_15
  have htail := MazurTransfer.order49_recurrence3_scaled2_tail
  have htail_empty : (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scalar2ScaledLeft.drop 512).isEmpty = true ∧ (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scalar2ScaledRight.drop 512).isEmpty = true := by
    rw [htail.1, htail.2]
    exact ⟨rfl, rfl⟩
  apply MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.eq_of_chunkedEq (chunk :=32) (fuel :=16)
  simp only [MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.chunkedEq, Bool.and_eq_true, beq_iff_eq, List.drop_drop]
  exact ⟨h0, ⟨h1, ⟨h2, ⟨h3, ⟨h4, ⟨h5, ⟨h6, ⟨h7, ⟨h8, ⟨h9, ⟨h10, ⟨h11, ⟨h12, ⟨h13, ⟨h14, ⟨h15, htail_empty⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩



end IntegerDenseCertificate
end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end
end MazurTransfer.Order49Recurrence3Standalone

theorem solution : MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scalar2ScaledLeft = MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scalar2ScaledRight := MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scalar2_scaled_checked
#print axioms solution
