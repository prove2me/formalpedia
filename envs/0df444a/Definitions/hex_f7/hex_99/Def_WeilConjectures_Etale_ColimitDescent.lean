-- Prove2me | Definitions.hex_f7.hex_99.Def_WeilConjectures_Etale_ColimitDescent
-- name    : WeilConjectures_Etale_ColimitDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:17.578671+00:00
-- url     : https://prove2.me/theorems/f799acd9-9308-4b85-90a5-e323834699c4
-- title:
--   Descent of finite data along a filtered colimit of rings
-- statement:
--   Let $F\colon I\to\mathrm{CommRing}$ be a filtered diagram with colimit $A=\varinjlim F_i$ (a colimit cocone preserved by the forgetful functor to sets).
--
--   - Every element of $A$ comes from some $F_i$; two elements of $F_i$ with the same image in $A$ become equal in some $F_j$, $i\to j$.
--   - Finitely many elements of $A$ come from a common stage. More generally, finitely many properties of morphisms $i\to j$, each stable under further composition and each satisfied somewhere, are satisfied simultaneously at one stage.
--   - Every polynomial over $A$ lifts to some stage without raising the degree; a monic polynomial lifts to a monic one; two polynomials over $F_i$ with the same image over $A$ become equal at a later stage.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Section 127, for instance Lemma 127.8 (tag 05N9), p. 314, of which these are the elementary ingredients. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Descent of finite data along a filtered colimit of rings -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial

namespace WeilConjectures.Etale.ColimDescent

universe u

variable {I : Type*} [Category I] [IsFiltered I] {F : I ⥤ CommRingCat.{u}} {c : Cocone F}
  [PreservesColimit F (forget CommRingCat.{u})]
  (hc : IsColimit c)

lemma exists_forall_of_stable {ι : Type*} {i : I} (Q : ι → ∀ ⦃j : I⦄, (i ⟶ j) → Prop)
    (hQ : ∀ a ⦃j k : I⦄ (f : i ⟶ j) (g : j ⟶ k), Q a f → Q a (f ≫ g))
    (hex : ∀ a, ∃ (j : I) (f : i ⟶ j), Q a f) (s : Finset ι) :
    ∃ (j : I) (f : i ⟶ j), ∀ a ∈ s, Q a f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 i, by simp⟩
  | insert a s _ ih =>
    obtain ⟨j₁, f₁, h₁⟩ := hex a
    obtain ⟨j₂, f₂, h₂⟩ := ih
    let m := IsFiltered.max j₁ j₂
    let u₁ := IsFiltered.leftToMax j₁ j₂
    let u₂ := IsFiltered.rightToMax j₁ j₂
    let h := IsFiltered.coeqHom (f₁ ≫ u₁) (f₂ ≫ u₂)
    have e : f₁ ≫ u₁ ≫ h = f₂ ≫ u₂ ≫ h := by
      rw [← Category.assoc, IsFiltered.coeq_condition, Category.assoc]
    refine ⟨_, f₁ ≫ u₁ ≫ h, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hQ b _ _ h₁
    · rw [e]; exact hQ b _ _ (h₂ b hb)

include hc

omit [IsFiltered I] in
lemma exists_rep (x : c.pt) : ∃ (i : I) (y : F.obj i), c.ι.app i y = x :=
  Concrete.isColimit_exists_rep F hc x

lemma exists_map_eq {i : I} (y y' : F.obj i) (h : c.ι.app i y = c.ι.app i y') :
    ∃ (j : I) (f : i ⟶ j), F.map f y = F.map f y' := by
  obtain ⟨k, f, g, e⟩ := Concrete.isColimit_exists_of_rep_eq F hc y y' h
  refine ⟨_, f ≫ IsFiltered.coeqHom f g, ?_⟩
  rw [F.map_comp, CommRingCat.comp_apply, e, ← CommRingCat.comp_apply, ← F.map_comp,
    ← IsFiltered.coeq_condition, F.map_comp, CommRingCat.comp_apply]

lemma exists_index_finset {ι : Type*} (x : ι → c.pt) (s : Finset ι) :
    ∃ i : I, ∀ a ∈ s, ∃ y : F.obj i, c.ι.app i y = x a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨IsFiltered.nonempty.some, by simp⟩
  | insert a s _ ih =>
    obtain ⟨i₁, y₁, h₁⟩ := exists_rep hc (x a)
    obtain ⟨i₂, h₂⟩ := ih
    refine ⟨IsFiltered.max i₁ i₂, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨F.map (IsFiltered.leftToMax i₁ i₂) y₁, by
        rw [← CommRingCat.comp_apply, c.w, h₁]⟩
    · obtain ⟨y, hy⟩ := h₂ b hb
      exact ⟨F.map (IsFiltered.rightToMax i₁ i₂) y, by
        rw [← CommRingCat.comp_apply, c.w, hy]⟩

omit [IsFiltered I] [PreservesColimit F (forget CommRingCat.{u})] hc in
lemma map_map_poly {i j : I} (f : i ⟶ j) (q : (F.obj i)[X]) :
    (q.map (F.map f).hom).map (c.ι.app j).hom = q.map (c.ι.app i).hom := by
  rw [Polynomial.map_map, ← CommRingCat.hom_comp, c.w]

lemma exists_poly_lift (p : c.pt[X]) :
    ∃ (i : I) (q : (F.obj i)[X]), q.map (c.ι.app i).hom = p ∧ q.natDegree ≤ p.natDegree := by
  classical
  obtain ⟨i, hi⟩ := exists_index_finset hc p.coeff p.support
  choose y hy using hi
  let q : (F.obj i)[X] :=
    ∑ k ∈ p.support.attach, C (y k.1 k.2) * X ^ k.1
  refine ⟨i, q, ?_, ?_⟩
  · simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
    conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
    rw [← Finset.sum_attach p.support]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hy]
  · refine (natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_)
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    exact le_natDegree_of_mem_supp _ k.2

lemma exists_monic_lift {p : c.pt[X]} (hp : p.Monic) :
    ∃ (i : I) (q : (F.obj i)[X]), q.Monic ∧ q.map (c.ι.app i).hom = p := by
  obtain ⟨i, q, hq, hdeg⟩ := exists_poly_lift hc p
  have h0 : (q.map (c.ι.app i).hom).coeff p.natDegree = 1 := by
    rw [hq]; exact hp.coeff_natDegree
  have h1 : c.ι.app i (q.coeff p.natDegree) = c.ι.app i 1 := by
    rw [coeff_map] at h0
    rw [map_one]; exact h0
  obtain ⟨j, f, hf⟩ := exists_map_eq hc _ _ h1
  refine ⟨j, q.map (F.map f).hom, ?_, by rw [map_map_poly, hq]⟩
  refine monic_of_natDegree_le_of_coeff_eq_one p.natDegree
    ((natDegree_map_le).trans hdeg) ?_
  rw [coeff_map]
  simpa using hf

lemma exists_map_poly_eq {i : I} (q q' : (F.obj i)[X])
    (h : q.map (c.ι.app i).hom = q'.map (c.ι.app i).hom) :
    ∃ (j : I) (f : i ⟶ j), q.map (F.map f).hom = q'.map (F.map f).hom := by
  classical
  obtain ⟨j, f, hf⟩ := exists_forall_of_stable
    (fun (k : ℕ) ⦃j : I⦄ (f : i ⟶ j) ↦ F.map f (q.coeff k) = F.map f (q'.coeff k))
    (fun k _ _ f g (e : F.map f (q.coeff k) = F.map f (q'.coeff k)) ↦ by
      simp only [F.map_comp, CommRingCat.comp_apply, e])
    (fun k ↦ exists_map_eq hc _ _ (by
      have := congrArg (fun r ↦ r.coeff k) h
      simpa only [coeff_map] using this))
    (q.support ∪ q'.support)
  refine ⟨j, f, Polynomial.ext fun k ↦ ?_⟩
  simp only [coeff_map]
  by_cases hk : k ∈ q.support ∪ q'.support
  · exact hf k hk
  · simp only [Finset.mem_union, mem_support_iff, not_or, not_not] at hk
    rw [hk.1, hk.2]

end WeilConjectures.Etale.ColimDescent


