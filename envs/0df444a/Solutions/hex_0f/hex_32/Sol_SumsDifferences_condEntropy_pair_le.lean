-- Prove2me | solution 1 for SumsDifferences.condEntropy_pair_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:01.497351+00:00
-- url     : https://prove2.me/submissions/cdfe0b8d-5661-45b4-975f-05fa578ef650

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Theorems.hex_97.hex_6d.Thm_SumsDifferences_pushEntropy_submodular

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (f : ι → α) (g : ι → β) (h : ι → γ) :
    condEntropy s p f (fun i => (g i, h i)) ≤ condEntropy s p f g := by
  have hsub := pushEntropy_submodular hp hsum f g h
  simp only [condEntropy]
  linarith
end SumsDifferences
