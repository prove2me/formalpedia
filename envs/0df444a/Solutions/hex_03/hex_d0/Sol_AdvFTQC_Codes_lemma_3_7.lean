-- Prove2me | solution 1 for AdvFTQC.Codes.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:06:51.125062+00:00
-- url     : https://prove2.me/submissions/e00bc0bd-bdae-4f29-a8af-e9950e4c9e1f

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode


open AdvFTQC.Codes in
theorem solution {F : Type*} [Field F] [Fintype F] {N : Type*} [Fintype N]
    (C : Submodule F (N → F)) (A : Set N) [DecidablePred (· ∈ A)] :
    dual (puncture C Aᶜ) = puncture (dual C ⊓ zeroOn A) Aᶜ := by
  -- for `y` vanishing on `A`, `y ⬝ᵥ c` is the sum over `Aᶜ`
  have key : ∀ y c : N → F, (∀ a ∈ A, y a = 0) →
      y ⬝ᵥ c = ∑ i : (Aᶜ : Set N), y i * c i := by
    intro y c hy
    rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ A)]
    have : ∑ i : {i // i ∈ A}, y i * c i = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hy i i.2, zero_mul])
    rw [this, zero_add]
    rfl
  ext x
  constructor
  · intro hx
    let y : N → F := fun n => if h : n ∈ A then 0 else x ⟨n, h⟩
    have hy : ∀ a ∈ A, y a = 0 := fun a ha => by simp [y, ha]
    have hres : (fun i : (Aᶜ : Set N) => y i) = x := by
      funext i; simp [y, show (i : N) ∉ A from i.2]
    refine ⟨y, ⟨?_, hy⟩, ?_⟩
    · intro c hc
      rw [key y c hy]
      have := hx (fun i : (Aᶜ : Set N) => c i) ⟨c, hc, rfl⟩
      rw [← this, dotProduct]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← hres]
    · exact hres
  · rintro ⟨y, ⟨hyd, hy⟩, rfl⟩
    rintro _ ⟨c, hc, rfl⟩
    have := hyd c hc
    rw [key y c hy] at this
    simpa [dotProduct, LinearMap.funLeft] using this
