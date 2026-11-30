-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPsiPG.QLevi.pgProj_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:48:58.324074+00:00
-- url     : https://prove2.me/submissions/69876cd3-f899-4a5f-b9ef-965a69ec6ff3

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_b0.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolic
import Theorems.hex_38.hex_26.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_ePG_true_eq
import Theorems.hex_9c.hex_14.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_ePG_false_eq
import Theorems.hex_d3.hex_53.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_two_true_eq
import Theorems.hex_3a.hex_15.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_two_false_eq
import Theorems.hex_5a.hex_76.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_levi_entry
import Theorems.hex_33.hex_63.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_levi_entry_last_col
import Theorems.hex_b9.hex_80.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_levi_entry_last_row
import Theorems.hex_2a.hex_08.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_levi_entry_last
import Theorems.hex_c1.hex_2a.Thm_GroundTheory_Automorphic_Parabolic_leviProj_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.QLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPsiPG.QLevi
theorem _root_.solution (i t : ℕ) (q : Qp k i t) (h : levi k (i + t) (q : GL (Fin (i + t)) k) ∈ HPG k i t) :
    pgProj k i t ⟨_, h⟩ = (levi k i (qBlocks k i t q).1, (qBlocks k i t q).2) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Units.ext
    ext a b
    show (leviProj k (ePG i t) (hpgIncl k i t ⟨_, h⟩) false : GL (Fin (i + 1)) k).val a b =
      ((levi k i (qBlocks k i t q).1 : GL (Fin (i + 1)) k) : Matrix (Fin (i + 1)) (Fin (i + 1)) k) a b
    rw [leviProj_apply]
    show ((levi k (i + t) (q : GL (Fin (i + t)) k) : GL (Fin (i + t + 1)) k) : Matrix _ _ k)
      (ePG i t ⟨false, a⟩) (ePG i t ⟨false, b⟩) = _
    induction a using Fin.lastCases with
    | last =>
      rw [ePG_false_last]
      induction b using Fin.lastCases with
      | last => rw [ePG_false_last, levi_entry_last, levi_entry_last]
      | cast b => rw [ePG_false_eq, levi_entry_last_row, levi_entry_last_row]
    | cast a =>
      rw [ePG_false_eq]
      induction b using Fin.lastCases with
      | last => rw [ePG_false_last, levi_entry_last_col, levi_entry_last_col]
      | cast b =>
        rw [ePG_false_eq, levi_entry, levi_entry]
        show _ = (leviProj k (two (stdSum (rfl : i + t = i + t))) q false : GL (Fin i) k).val a b
        rw [leviProj_apply, two_false_eq, two_false_eq]
  · apply Units.ext
    ext a b
    show (leviProj k (ePG i t) (hpgIncl k i t ⟨_, h⟩) true : GL (Fin t) k).val a b =
      (leviProj k (two (stdSum (rfl : i + t = i + t))) q true : GL (Fin t) k).val a b
    rw [leviProj_apply, leviProj_apply]
    show ((levi k (i + t) (q : GL (Fin (i + t)) k) : GL (Fin (i + t + 1)) k) : Matrix _ _ k)
      (ePG i t ⟨true, a⟩) (ePG i t ⟨true, b⟩) = _
    rw [ePG_true_eq, ePG_true_eq, levi_entry, two_true_eq, two_true_eq]
end GlobalTheory.CompanionTheory.BZPsiPG.QLevi
