-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.tq_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:09.261778+00:00
-- url     : https://prove2.me/submissions/951125ef-e6fe-44b3-845c-69095669b255

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_21.hex_7c.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_upper_rel
import Theorems.hex_41.hex_70.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_not_upper_eq_diag
import Theorems.hex_da.hex_32.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_cancel_left
import Theorems.hex_54.hex_de.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_tqFam_lt
import Theorems.hex_a9.hex_29.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_tqFam_ge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HeckeFamilyMatrices.CosetReps.mat_slMk

set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution {q : ℕ} (hq : q.Prime) (σ g g' : SL(2, ℤ)) (i i' : Fin (q + 1))
    (h : mat g * tqFam q σ i = mat g' * tqFam q σ i') : i = i' := by
  by_cases hi : (i : ℕ) < q <;> by_cases hi' : (i' : ℕ) < q
  · have h2 := cancel_left g g' h
    rw [tqFam_lt σ i hi, tqFam_lt σ i' hi'] at h2
    exact Fin.ext (upper_rel hi hi' _ h2)
  · have h2 := cancel_left g g' h
    rw [tqFam_lt σ i hi, tqFam_ge σ i' hi'] at h2
    exact (not_upper_eq_diag hq _ _ h2).elim
  · have h2 := cancel_left g' g h.symm
    rw [tqFam_lt σ i' hi', tqFam_ge σ i hi] at h2
    exact (not_upper_eq_diag hq _ _ h2).elim
  · have := i.isLt
    have := i'.isLt
    exact Fin.ext (by omega)
end GlobalTheory.HeckeFamilyMatrices.CosetReps
