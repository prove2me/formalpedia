-- Prove2me | solution 1 for SumsDifferences.pushEntropy_eq_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:10.980866+00:00
-- url     : https://prove2.me/submissions/d24ea1ac-ca90-492c-86a1-31c6b8a862b6

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Theorems.hex_d2.hex_21.Thm_SumsDifferences_pushEntropy_congr
public import Theorems.hex_4d.hex_49.Thm_SumsDifferences_pushEntropy_comp_le


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
namespace SumsDifferences
theorem _root_.solution [DecidableEq α] [DecidableEq γ] {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) {f : ι → α} {g : ι → γ} (ψ : α → γ) (χ : γ → α)
    (h1 : ∀ i ∈ s, ψ (f i) = g i) (h2 : ∀ i ∈ s, χ (g i) = f i) :
    pushEntropy s p f = pushEntropy s p g := by
  refine le_antisymm ?_ ?_
  · calc pushEntropy s p f = pushEntropy s p (fun i => χ (g i)) := pushEntropy_congr
          (fun i hi => (h2 i hi).symm)
      _ ≤ pushEntropy s p g := pushEntropy_comp_le hp g χ
  · calc pushEntropy s p g = pushEntropy s p (fun i => ψ (f i)) := pushEntropy_congr
          (fun i hi => (h1 i hi).symm)
      _ ≤ pushEntropy s p f := pushEntropy_comp_le hp f ψ
end SumsDifferences
