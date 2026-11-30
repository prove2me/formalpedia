-- Prove2me | solution 1 for SumsDifferences.NonShannon.pushWeight_eq_sum_ite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:42:12.990196+00:00
-- url     : https://prove2.me/submissions/9c3885bf-7a24-4970-b173-5b18ad97537f

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} {γ : Type*} [DecidableEq γ]
    (F : ι → γ) (a : γ) : pushWeight s p F a = ∑ j ∈ s, p j * (if F j = a then 1 else 0) := by
  unfold pushWeight
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
end SumsDifferences.NonShannon
