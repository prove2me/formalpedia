-- Prove2me | solution 1 for NUS.Bernoulli.expect_reindexOutcome
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:31:05.708676+00:00
-- url     : https://prove2.me/submissions/cdc552b7-53cc-4955-af07-3baba56914d2

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_c5.hex_3d.Thm_NUS_Bernoulli_wt_reindexOutcome
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (e : a ≃ b) (θ : ℝ) (F : (a → Bool) → ℝ) :
    expect θ F = expect θ (fun w : b → Bool => F (reindexOutcome e w)) := by
  unfold expect
  rw [← Equiv.sum_comp (Equiv.piCongrLeft (fun _ : b => Bool) e).symm
    (fun w => wt θ w * F w)]
  apply Finset.sum_congr rfl
  intro w hw
  have hq : (Equiv.piCongrLeft (fun _ : b => Bool) e).symm w = reindexOutcome e w := by
    funext t
    simp [reindexOutcome]
  rw [hq]
  rw [wt_reindexOutcome]
end NUS.Bernoulli
