-- Prove2me | solution 1 for GlobalTheory.ScaleSelfDual.cong_of_char
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:39:29.394246+00:00
-- url     : https://prove2.me/submissions/923bde63-b27f-4d76-bbff-b5a25a585ed1

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.FractionalIdeal.Basic
import Mathlib.Data.Matrix.Mul
set_option autoImplicit false
open NumberField Matrix
open scoped nonZeroDivisors
theorem solution {E A : Type} [Field E] [NumberField E] [CommRing A] {ι : E →+* A} {n : ℕ}
  {Lc : Submodule (𝓞 E) (Fin n → E) → AddSubgroup (Fin n → A)} {𝔠 : FractionalIdeal (𝓞 E)⁰ E} {N M N' M' : Submodule (𝓞 E) (Fin n → E)}
    (hM : ∀ y, y ∈ Lc M → ∀ c ∈ 𝔠, ι c • y ∈ Lc N) (hM' : ∀ y, (∀ c ∈ 𝔠, ι c • y ∈ Lc N') → y ∈ Lc M')
    (g : Matrix (Fin n) (Fin n) A) (hg : ∀ y ∈ Lc N, g *ᵥ y - y ∈ Lc N') : ∀ y ∈ Lc M, g *ᵥ y - y ∈ Lc M' := by
  intro y hy
  apply hM'
  intro c hc
  rw [smul_sub, ← Matrix.mulVec_smul]
  exact hg _ (hM y hy c hc)
