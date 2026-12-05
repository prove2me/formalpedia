-- Prove2me | Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
-- name    : WeilConjectures_CurveTrace_ExtendFunctor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:52.578313+00:00
-- url     : https://prove2.me/theorems/ff02bb83-14ec-42cd-9894-d321b8a8c431
-- title:
--   An additive functor commutes with extending an $\mathbb N$-indexed complex by zero to $\mathbb Z$
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an additive functor between preadditive categories with zero objects, and $K$ a cochain complex in $\mathcal C$ indexed by $\mathbb N$. Extending by zero to $\mathbb Z$ (zero in negative degrees) gives a complex $\tilde K$.
--
--   - In each degree $q\in\mathbb Z$, an isomorphism $F(\tilde K^q)\cong\widetilde{F(K)}^q$: the canonical one for $q\ge0$, and the unique one between zero objects for $q<0$.
--   - These components form an isomorphism of cochain complexes $F(\tilde K)\cong\widetilde{F(K)}$.
--
--   **Formalization Note.** The extension is Mathlib's `HomologicalComplex.extend` along `ComplexShape.embeddingUpNat`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An additive functor commutes with extending an $\mathbb N$-indexed complex by zero to $\mathbb Z$ -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ)

/-- The degreewise isomorphism between `F` applied to the extension of `K` and the extension of `F K`. -/
def mapExtendComponent : ∀ q : ℤ,
    F.obj ((K.extend ComplexShape.embeddingUpNat).X q) ≅
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend ComplexShape.embeddingUpNat).X q
  | .ofNat q => F.mapIso (K.extendXIso (i := q) ComplexShape.embeddingUpNat (by rfl)) ≪≫
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendXIso
        (i := q) ComplexShape.embeddingUpNat (by rfl)).symm
  | .negSucc q =>
      (Functor.map_isZero F (K.isZero_extend_X ComplexShape.embeddingUpNat (.negSucc q)
        (by intro i; simp))).iso
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).isZero_extend_X
          ComplexShape.embeddingUpNat (.negSucc q) (by intro i; simp))

/-- The isomorphism of cochain complexes between `F` applied to the extension by zero of `K` and the extension by zero of `F K`. -/
def mapExtendIso :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat)) ≅
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend ComplexShape.embeddingUpNat) :=
  HomologicalComplex.Hom.isoOfComponents (mapExtendComponent F K) (by
    intro i j h
    change i + 1 = j at h
    subst j
    cases i with
    | ofNat i =>
      change (mapExtendComponent F K (i : ℤ)).hom ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend ComplexShape.embeddingUpNat).d
          (i : ℤ) ((i + 1 : ℕ) : ℤ) =
        F.map ((K.extend ComplexShape.embeddingUpNat).d (i : ℤ) ((i + 1 : ℕ) : ℤ)) ≫
          (mapExtendComponent F K ((i + 1 : ℕ) : ℤ)).hom
      rw [K.extend_d_eq (i := i) (j := i + 1) ComplexShape.embeddingUpNat (by rfl) (by rfl),
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend_d_eq
          (i := i) (j := i + 1) ComplexShape.embeddingUpNat (by rfl) (by rfl))]
      simp [mapExtendComponent, Functor.map_comp, Category.assoc]
    | negSucc i =>
      exact (Functor.map_isZero F
        (K.isZero_extend_X ComplexShape.embeddingUpNat (.negSucc i) (by intro n; simp))).eq_of_src _ _)

end WeilConjectures.CurveTrace


