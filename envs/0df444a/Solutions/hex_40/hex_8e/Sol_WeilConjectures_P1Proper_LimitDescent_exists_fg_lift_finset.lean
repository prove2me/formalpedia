-- Prove2me | solution 1 for WeilConjectures.P1Proper.LimitDescent.exists_fg_lift_finset
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:30.400711+00:00
-- url     : https://prove2.me/submissions/987ac5e7-d62a-4809-89ff-d535194f1fee

import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit
import Theorems.hex_88.hex_e0.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_lift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.LimitDescent.exists_fg_lift_finset`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.P1Proper.LimitDescent

universe u

section Limits

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]

/-- Finitely many elements of a tensor product come from a finitely generated subalgebra -/
theorem _root_.solution {T₀ : Subalgebra R₀ B} (hT₀ : T₀.FG) {ι : Type*} (s : Finset ι)
    (y : ι → R ⊗[R₀] B) :
    ∃ (T : Subalgebra R₀ B) (_ : T₀ ≤ T), T.FG ∧ ∀ i ∈ s, ∃ x : R ⊗[R₀] T,
      rmap (R := R) T.val x = y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨T₀, le_rfl, hT₀, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert i s hi ih =>
    obtain ⟨T₁, h₁, hT₁, H₁⟩ := ih
    obtain ⟨T₂, h₂, hT₂, x, hx⟩ := exists_fg_lift (R := R) hT₁ (y i)
    refine ⟨T₂, h₁.trans h₂, hT₂, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨x, hx⟩
    · obtain ⟨x', hx'⟩ := H₁ j hj
      exact ⟨rmap (R := R) (Subalgebra.inclusion h₂) x', by rw [rmap_val_inclusion, hx']⟩

end Limits

section Steps

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

end Steps

section Unramified

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra R₀ S] [IsScalarTower R₀ R S]

end Unramified

section Flat

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

end Flat

section Main

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]
  {S : Type u} [CommRing S] [Algebra R S]

end Main

end WeilConjectures.P1Proper.LimitDescent
end

end
