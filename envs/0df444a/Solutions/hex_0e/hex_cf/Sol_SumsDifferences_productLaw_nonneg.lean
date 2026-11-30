-- Prove2me | solution 1 for SumsDifferences.productLaw_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:43:03.77665+00:00
-- url     : https://prove2.me/submissions/7c9a0865-a3c5-4bb1-9baa-16ba13502d59

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι ν α β γ : Type*}
namespace SumsDifferences
theorem _root_.solution {p : ι → ℝ} {r : ν → ℝ} {Ω : Finset ι} {Λ : Finset ν}
    (hp : ∀ i ∈ Ω, 0 ≤ p i) (hr : ∀ j ∈ Λ, 0 ≤ r j) :
    ∀ z ∈ Ω ×ˢ Λ, 0 ≤ productLaw p r z := by
  intro z hz
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
  exact mul_nonneg (hp _ h1) (hr _ h2)
end SumsDifferences
