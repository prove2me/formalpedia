-- Prove2me | solution 1 for WeilConjectures.Etale.generatorTrace_section_eq_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:01:09.371204+00:00
-- url     : https://prove2.me/submissions/f9f0eed2-fe49-4e30-b99e-904c1f8afcc4

import Mathlib
import Theorems.hex_09.hex_41.Thm_WeilConjectures_Etale_exists_etale_generatorTrace_isIso_mem
import Theorems.hex_b9.hex_d3.Thm_WeilConjectures_Etale_generatorTrace_inv_transfer_eq

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generatorTrace_section_eq_of_connected`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- On a connected scheme, the section given by an étale neighbourhood with bijective trace is independent of it -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) (hd : 1 ≤ d) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (htrans : ∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
      (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν)
    (hchart : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ),
      tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν)
    {V V₁ V₂ : Scheme.{0}} (a : V ⟶ U) [Etale a] [ConnectedSpace V] (b₁ : V₁ ⟶ V) [Etale b₁] (b₂ : V₂ ⟶ V)
    [Etale b₂] (y₁ : V₁) (y₂ : V₂) (ν : ℕ) [IsIso (tr (b₁ ≫ a) ν)] [IsIso (tr (b₂ ≫ a) ν)] :
    inv (tr (b₁ ≫ a) ν) ≫ (compactH j (2 * d)).map (genTransition a b₁ (Lam.{0} ℓ ν)) =
      inv (tr (b₂ ≫ a) ν) ≫ (compactH j (2 * d)).map (genTransition a b₂ (Lam.{0} ℓ ν)) := by

  let sec : ∀ {W : Scheme.{0}} (b : W ⟶ V) (_ : Etale b) (_ : IsIso (tr (b ≫ a) ν)),
      Lam.{0} ℓ ν ⟶ (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) :=
    fun b _ _ ↦ inv (tr (b ≫ a) ν) ≫ (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν))
  have hv8 : ∀ {W W' : Scheme.{0}} (b : W ⟶ V) (hb : Etale b) (hi : IsIso (tr (b ≫ a) ν))
      (b' : W' ⟶ V) (hb' : Etale b') (hi' : IsIso (tr (b' ≫ a) ν)) (w : W) (w' : W'), b w = b' w' →
      sec b hb hi = sec b' hb' hi' := fun b _ _ b' _ _ w w' h ↦
    generatorTrace_inv_transfer_eq ℓ hℓ d hd j p hp tr htrans hchart a b b' w w' h ν
  let s₁ := sec b₁ inferInstance inferInstance
  let A : Set V := {y | ∃ (W : Scheme.{0}) (b : W ⟶ V) (hb : Etale b) (hi : IsIso (tr (b ≫ a) ν)) (w : W),
    b w = y ∧ sec b hb hi = s₁}
  let B : Set V := {y | ∃ (W : Scheme.{0}) (b : W ⟶ V) (hb : Etale b) (hi : IsIso (tr (b ≫ a) ν)) (w : W),
    b w = y ∧ sec b hb hi ≠ s₁}
  have hA : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨W, b, hb, hi, w, rfl, hs⟩
    exact ⟨Set.range b.base, by rintro _ ⟨w', rfl⟩; exact ⟨W, b, hb, hi, w', rfl, hs⟩,
      b.isOpenMap.isOpen_range, ⟨w, rfl⟩⟩
  have hB : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨W, b, hb, hi, w, rfl, hs⟩
    exact ⟨Set.range b.base, by rintro _ ⟨w', rfl⟩; exact ⟨W, b, hb, hi, w', rfl, hs⟩,
      b.isOpenMap.isOpen_range, ⟨w, rfl⟩⟩
  have hcov : Set.univ ⊆ A ∪ B := by
    intro y _
    obtain ⟨W, b, hb, w, hw, hi⟩ := exists_etale_generatorTrace_isIso_mem ℓ hℓ d hd j p hp tr htrans hchart a y
    by_cases h : sec b hb (hi ν) = s₁
    · exact Or.inl ⟨W, b, hb, hi ν, w, hw, h⟩
    · exact Or.inr ⟨W, b, hb, hi ν, w, hw, h⟩
  by_contra hne
  have h₂ : b₂ y₂ ∈ B := ⟨V₂, b₂, inferInstance, inferInstance, y₂, rfl, fun h ↦ hne h.symm⟩
  have h₁ : b₁ y₁ ∈ A := ⟨V₁, b₁, inferInstance, inferInstance, y₁, rfl, rfl⟩
  obtain ⟨y, -, ⟨W, b, hb, hi, w, hw, hs⟩, ⟨W', b', hb', hi', w', hw', hs'⟩⟩ :=
    isPreconnected_univ A B hA hB hcov ⟨_, trivial, h₁⟩ ⟨_, trivial, h₂⟩
  exact hs' ((hv8 b' hb' hi' b hb hi w' w (hw'.trans hw.symm)).trans hs)

end WeilConjectures.Etale
end

end
