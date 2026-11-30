-- Prove2me | solution 1 for NUS.Bernoulli.expect_prod_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:35:05.924018+00:00
-- url     : https://prove2.me/submissions/53fbc69d-1304-4f6a-a10a-3f99c1c7248e

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution (θ : ℝ) (g : ι → Bool → ℝ) :
    expect θ (fun ω => ∏ t, g t (ω t)) = ∏ t, (θ * g t true + (1 - θ) * g t false) := by
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    fun t b => (if b then θ else 1 - θ) * g t b
  rw [Fintype.piFinset_univ] at h
  unfold expect wt
  calc ∑ ω : ι → Bool, (∏ t, if ω t then θ else 1 - θ) * ∏ t, g t (ω t)
      = ∑ ω : ι → Bool, ∏ t, (if ω t then θ else 1 - θ) * g t (ω t) :=
        Finset.sum_congr rfl fun ω _ => (Finset.prod_mul_distrib).symm
    _ = ∏ t, ∑ b : Bool, (if b then θ else 1 - θ) * g t b := h.symm
    _ = ∏ t, (θ * g t true + (1 - θ) * g t false) :=
        Finset.prod_congr rfl fun t _ => by rw [Fintype.sum_bool]; simp
end NUS.Bernoulli
