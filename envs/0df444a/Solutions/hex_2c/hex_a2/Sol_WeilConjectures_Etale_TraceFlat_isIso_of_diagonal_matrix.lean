-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.isIso_of_diagonal_matrix
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:46.433072+00:00
-- url     : https://prove2.me/submissions/3dd6caf7-27f8-411a-95be-9a3baf5ca1cb

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.isIso_of_diagonal_matrix`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale.TraceFlat

/-- A morphism with an invertible diagonal block matrix is an isomorphism -/
theorem _root_.solution {A : Type*} [Category A] [Preadditive A]
    {I J : Type*} [Fintype I] {S T : A} (D : I → A) (E : J → A)
    (i : I → J) (hi : Function.Injective i) (g : S ⟶ T)
    (l : ∀ t, D t ⟶ S) (r : ∀ t, T ⟶ E t)
    (hl : ∀ {Z : A} {m n : S ⟶ Z}, (∀ t, l t ≫ m = l t ≫ n) → m = n)
    (hr : ∀ {Z : A} {m n : Z ⟶ T}, (∀ t, m ≫ r t = n ≫ r t) → m = n)
    (hdiag : ∀ t, IsIso (l t ≫ g ≫ r (i t)))
    (hoff : ∀ t s, i t ≠ s → l t ≫ g ≫ r s = 0)
    (hzero : ∀ s, (∀ t, i t ≠ s) → r s = 0) : IsIso g := by
  classical
  let k (t : I) : D t ≅ E (i t) := by
    letI := hdiag t
    exact asIso (l t ≫ g ≫ r (i t))
  have hk (t : I) : (k t).hom = l t ≫ g ≫ r (i t) := rfl
  let q (t : I) : T ⟶ S := r (i t) ≫ (k t).inv ≫ l t
  have hleft (t : I) : l t ≫ g ≫ ∑ s, q s = l t := by
    simp only [Preadditive.comp_sum]
    calc
      _ = l t ≫ g ≫ q t := by
        apply Finset.sum_eq_single t
        · intro s _ hst
          have h := hoff t (i s) (fun e ↦ hst (hi e.symm))
          simpa only [q, Category.assoc, zero_comp] using
            congrArg (fun m ↦ m ≫ (k s).inv ≫ l s) h
        · simp
      _ = l t := by
        change l t ≫ g ≫ r (i t) ≫ (k t).inv ≫ l t = _
        simpa only [hk, Category.assoc, Category.id_comp] using (k t).hom_inv_id_assoc (l t)
  have hright (s : J) : (∑ t, q t) ≫ g ≫ r s = r s := by
    rw [Preadditive.sum_comp]
    by_cases he : ∃ t, i t = s
    · obtain ⟨t, rfl⟩ := he
      calc
        _ = q t ≫ g ≫ r (i t) := by
          apply Finset.sum_eq_single t
          · intro v _ hvt
            have h := hoff v (i t) (fun e ↦ hvt (hi e))
            simp only [q, Category.assoc, h, comp_zero]
          · simp
        _ = _ := by
          simpa only [q, Category.assoc, hk, Category.comp_id] using
            congrArg (fun m ↦ r (i t) ≫ m) (k t).inv_hom_id
    · have h := hzero s (fun t ht ↦ he ⟨t, ht⟩)
      simp [h]
  refine ⟨⟨∑ t, q t, hl (fun t ↦ ?_), hr (fun s ↦ ?_)⟩⟩
  · simpa only [Category.assoc, Category.comp_id] using hleft t
  · simpa only [Category.assoc, Category.id_comp] using hright s

end WeilConjectures.Etale.TraceFlat
end

end
