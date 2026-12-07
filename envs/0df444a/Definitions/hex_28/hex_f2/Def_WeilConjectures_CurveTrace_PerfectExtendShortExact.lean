-- Prove2me | Definitions.hex_28.hex_f2.Def_WeilConjectures_CurveTrace_PerfectExtendShortExact
-- name    : WeilConjectures_CurveTrace_PerfectExtendShortExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:46.995128+00:00
-- url     : https://prove2.me/theorems/28f29cd1-77bb-5f73-9b35-2cffeb4eb574
-- title:
--   Extending complexes from N to Z by zero preserves short exact sequences
-- statement:
--   In an abelian category, applying the extension functor along $\mathbb N\hookrightarrow\mathbb Z$ (Mathlib's `ComplexShape.embeddingUpNat.extendFunctor`, zero in negative degrees) to a short exact sequence of cochain complexes indexed by $\mathbb N$ gives a short exact sequence of complexes indexed by $\mathbb Z$.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extending complexes from N to Z by zero preserves short exact sequences -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C]
  (S : ShortComplex (CochainComplex C ℕ)) (hS : S.ShortExact)

include hS in
theorem extendNat_shortExact :
    (S.map (ComplexShape.embeddingUpNat.extendFunctor C)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro q
  cases q with
  | ofNat q =>
    let T := (S.map (ComplexShape.embeddingUpNat.extendFunctor C)).map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) (q : ℤ))
    have e : T ≅ S.map (HomologicalComplex.eval C (ComplexShape.up ℕ) q) :=
      ShortComplex.isoMk (S.X₁.extendXIso ComplexShape.embeddingUpNat (i := q) rfl)
        (S.X₂.extendXIso ComplexShape.embeddingUpNat (i := q) rfl)
        (S.X₃.extendXIso ComplexShape.embeddingUpNat (i := q) rfl)
        (by
          change _ ≫ S.f.f q = (extendMap S.f ComplexShape.embeddingUpNat).f (q : ℤ) ≫ _
          rw [extendMap_f S.f ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) (by rfl)]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
        (by
          change _ ≫ S.g.f q = (extendMap S.g ComplexShape.embeddingUpNat).f (q : ℤ) ≫ _
          rw [extendMap_f S.g ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) (by rfl)]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    exact ShortComplex.shortExact_of_iso e.symm
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS q)
  | negSucc q =>
    let T := (S.map (ComplexShape.embeddingUpNat.extendFunctor C)).map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) (.negSucc q))
    have h₁ : IsZero T.X₁ := S.X₁.isZero_extend_X ComplexShape.embeddingUpNat (.negSucc q)
      (by intro i; simp)
    have h₂ : IsZero T.X₂ := S.X₂.isZero_extend_X ComplexShape.embeddingUpNat (.negSucc q)
      (by intro i; simp)
    have h₃ : IsZero T.X₃ := S.X₃.isZero_extend_X ComplexShape.embeddingUpNat (.negSucc q)
      (by intro i; simp)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ T h₂)
      (h₁.mono T.f) (h₃.epi T.g)

end WeilConjectures.CurveTrace


