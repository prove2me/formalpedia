-- Prove2me | solution 1 for SumsDifferences.pushEntropy_productLaw_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:13.701133+00:00
-- url     : https://prove2.me/submissions/4f4a4fc7-e49a-46f1-9395-4969735f966a

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Theorems.hex_f9.hex_e7.Thm_SumsDifferences_pushWeight_productLaw_pair
public import Theorems.hex_c9.hex_a1.Thm_SumsDifferences_entropy_product
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg
public import Theorems.hex_ae.hex_49.Thm_SumsDifferences_sum_pushWeight


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι ν α β γ : Type*}
namespace SumsDifferences
theorem _root_.solution [DecidableEq α] [DecidableEq β] {Ω : Finset ι} {Λ : Finset ν}
    {p : ι → ℝ} {r : ν → ℝ} (hp : ∀ i ∈ Ω, 0 ≤ p i) (hr : ∀ j ∈ Λ, 0 ≤ r j)
    (hpsum : ∑ i ∈ Ω, p i = 1) (hrsum : ∑ j ∈ Λ, r j = 1) (f : ι → α) (g : ν → β) :
    pushEntropy (Ω ×ˢ Λ) (productLaw p r) (fun z => (f z.1, g z.2))
      = pushEntropy Ω p f + pushEntropy Λ r g := by
  classical
  have himg : (Ω ×ˢ Λ).image (fun z : ι × ν => (f z.1, g z.2)) = (Ω.image f) ×ˢ (Λ.image g) := by
    ext c
    obtain ⟨a, b⟩ := c
    simp only [Finset.mem_image, Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i, j⟩, hz, h1, h2⟩
      exact ⟨⟨i, hz.1, h1⟩, ⟨j, hz.2, h2⟩⟩
    · rintro ⟨⟨i, hi, h1⟩, j, hj, h2⟩
      exact ⟨(i, j), ⟨hi, hj⟩, h1, h2⟩
  have hstep : ∑ c ∈ (Ω.image f) ×ˢ (Λ.image g),
        Real.negMulLog (pushWeight (Ω ×ˢ Λ) (productLaw p r) (fun z => (f z.1, g z.2)) c)
      = ∑ c ∈ (Ω.image f) ×ˢ (Λ.image g),
        Real.negMulLog (pushWeight Ω p f c.1 * pushWeight Λ r g c.2) :=
    Finset.sum_congr rfl fun c _ => congrArg Real.negMulLog
      (pushWeight_productLaw_pair Ω Λ p r f g c.1 c.2)
  simp only [pushEntropy, himg, entropy]
  rw [hstep]
  exact entropy_product (S := Ω.image f) (T := Λ.image g)
    (fun a _ => pushWeight_nonneg hp a) (fun b _ => pushWeight_nonneg hr b)
    (by rw [sum_pushWeight, hpsum]) (by rw [sum_pushWeight, hrsum])
end SumsDifferences
