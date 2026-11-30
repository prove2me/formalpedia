-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPsiPG.QLevi.levi_mem_HPG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:48:54.978946+00:00
-- url     : https://prove2.me/submissions/eb5283e6-2a13-4b1c-9728-4c27cd1a8384

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_b0.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolic
import Theorems.hex_38.hex_26.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_ePG_true_eq
import Theorems.hex_9c.hex_14.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_ePG_false_eq
import Theorems.hex_d3.hex_53.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_two_true_eq
import Theorems.hex_3a.hex_15.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_two_false_eq
import Theorems.hex_5a.hex_76.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_levi_entry
import Theorems.hex_33.hex_63.Thm_GlobalTheory_CompanionTheory_BZPsiPG_QLevi_levi_entry_last_col
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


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
theorem _root_.solution (i t : ℕ) (q : Qp k i t) : levi k (i + t) (q : GL (Fin (i + t)) k) ∈ HPG k i t := by
  show ((levi k (i + t) (q : GL (Fin (i + t)) k) : Mir k (i + t)) : GL (Fin (i + t + 1)) k) ∈ parab k (ePG i t)
  refine mem_parab_iff.2 ?_
  intro a c x y hac
  obtain ⟨rfl, rfl⟩ : a = true ∧ c = false := by
    revert hac; cases a <;> cases c <;> decide
  have hx : ePG i t ⟨true, x⟩ = Fin.castSucc (Fin.natAdd i (x : Fin t)) := ePG_true_eq i t x
  rw [hx]
  induction (y : Fin (i + 1)) using Fin.lastCases with
  | last =>
    rw [ePG_false_last]
    exact levi_entry_last_col _ _ _
  | cast y =>
    rw [ePG_false_eq, levi_entry]
    have := mem_parab_iff.1 q.2 true false (x : Fin t) (y : Fin i) (by decide)
    rwa [two_true_eq, two_false_eq] at this
end GlobalTheory.CompanionTheory.BZPsiPG.QLevi
