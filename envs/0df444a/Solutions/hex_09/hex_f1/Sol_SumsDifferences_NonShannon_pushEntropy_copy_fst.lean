-- Prove2me | solution 1 for SumsDifferences.NonShannon.pushEntropy_copy_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:36.824389+00:00
-- url     : https://prove2.me/submissions/0db8d4dd-f75f-40de-b9ef-694ada72bd69

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Theorems.hex_23.hex_8f.Thm_SumsDifferences_NonShannon_copy_sum_fst
public import Theorems.hex_c5.hex_53.Thm_SumsDifferences_NonShannon_pushWeight_copy_fst
public import Theorems.hex_14.hex_3b.Thm_SumsDifferences_sum_negMulLog_pushWeight


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    [DecidableEq α] (F : ι → α) :
    pushEntropy (copySet s K) (copyW s p K) (fun q => F q.1) = pushEntropy s p F := by
  rw [← sum_negMulLog_pushWeight, ← sum_negMulLog_pushWeight]
  have : ∀ q ∈ copySet s K,
      -(copyW s p K q * Real.log (pushWeight (copySet s K) (copyW s p K) (fun q => F q.1) (F q.1)))
        = copyW s p K q * (-(Real.log (pushWeight s p F (F q.1)))) := by
    intro q _; rw [pushWeight_copy_fst hp K F]; ring
  rw [Finset.sum_congr rfl this, copy_sum_fst hp K (fun i => -(Real.log (pushWeight s p F (F i))))]
  exact Finset.sum_congr rfl fun i _ => by ring
end SumsDifferences.NonShannon
