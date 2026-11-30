-- Prove2me | solution 1 for SumsDifferences.pushEntropy_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:36.767925+00:00
-- url     : https://prove2.me/submissions/a421789f-1acc-469f-aa62-b309bb56f82a

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Theorems.hex_91.hex_14.Thm_SumsDifferences_pushWeight_image

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {φ : ι → κ} (hinj : Set.InjOn φ s) (p : κ → ℝ)
    (f : κ → α) :
    pushEntropy (s.image φ) p f = pushEntropy s (fun i => p (φ i)) (fun i => f (φ i)) := by
  classical
  rw [pushEntropy, pushEntropy, Finset.image_image]
  exact Finset.sum_congr rfl fun a _ => by rw [pushWeight_image hinj]
end SumsDifferences
