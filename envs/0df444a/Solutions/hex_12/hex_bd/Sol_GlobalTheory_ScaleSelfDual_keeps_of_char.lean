-- Prove2me | solution 1 for GlobalTheory.ScaleSelfDual.keeps_of_char
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:39:35.736998+00:00
-- url     : https://prove2.me/submissions/a3ed1450-8eaf-4d35-abbe-600c39365f79

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.FractionalIdeal.Basic
import Mathlib.Data.Matrix.Mul
set_option autoImplicit false
open NumberField Matrix
open scoped nonZeroDivisors
theorem solution {E A : Type} [Field E] [NumberField E] [CommRing A] {ι : E →+* A} {n : ℕ}
  {Lc : Submodule (𝓞 E) (Fin n → E) → AddSubgroup (Fin n → A)} {𝔠 : FractionalIdeal (𝓞 E)⁰ E} {N M : Submodule (𝓞 E) (Fin n → E)}
    (hM : ∀ y, y ∈ Lc M ↔ ∀ c ∈ 𝔠, ι c • y ∈ Lc N) (g : Matrix (Fin n) (Fin n) A)
    (hg : ∀ y, y ∈ Lc N ↔ g *ᵥ y ∈ Lc N) : ∀ y, y ∈ Lc M ↔ g *ᵥ y ∈ Lc M := by
  intro y
  rw [hM y, hM (g *ᵥ y)]
  constructor
  · intro h c hc
    rw [← Matrix.mulVec_smul]
    exact (hg _).mp (h c hc)
  · intro h c hc
    apply (hg _).mpr
    rw [Matrix.mulVec_smul]
    exact h c hc
