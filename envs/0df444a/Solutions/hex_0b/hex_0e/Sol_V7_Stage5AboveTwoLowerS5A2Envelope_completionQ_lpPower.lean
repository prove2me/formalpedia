-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_lpPower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:03:25.447062+00:00
-- url     : https://prove2.me/submissions/e7fc3fa7-05e8-4d85-9a37-94928c4f53db

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_e7.hex_f0.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionSign_sq

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (hxi₁ : ∀ i < T, data₁.xi i = 1 ∨ data₁.xi i = -1)
    (hxi₂ : ∀ i < T, data₂.xi i = 1 ∨ data₂.xi i = -1)
    (r : ℝ) (x : Point d) :
    O3.lpPower r (completionQ data₁ data₂ hdistinct₁ hdistinct₂ x) =
      O3.lpPower r x := by
  let π := completionPerm data₁ data₂ hdistinct₁ hdistinct₂
  unfold O3.lpPower
  apply Finset.sum_bij (fun k _ => π.symm k)
  · intro k _
    exact Finset.mem_univ _
  · intro i _ j _ hij
    exact π.symm.injective hij
  · intro j _
    exact ⟨π j, Finset.mem_univ _, π.symm_apply_apply j⟩
  · intro k _
    have hs := completionSign_sq data₁ data₂ hxi₁ hxi₂ k
    have hsabs : |completionSign data₁ data₂ k| = 1 := by
      have habssq : |completionSign data₁ data₂ k| ^ (2 : ℕ) = 1 := by
        rw [sq_abs, hs]
      nlinarith [abs_nonneg (completionSign data₁ data₂ k)]
    unfold completionQ
    rw [abs_mul, hsabs, one_mul]
end V7.Stage5AboveTwoLowerS5A2Envelope
