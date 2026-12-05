-- Prove2me | Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality
-- name    : WeilConjectures_CurveTrace_ExtendNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T13:25:09.121086+00:00
-- url     : https://prove2.me/theorems/59eacae9-b25c-4b44-870e-ad643caf0b68
-- title:
--   Naturality of the comparison between an additive functor and extension by zero from $\mathbb N$ to $\mathbb Z$
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an additive functor between preadditive categories with zero objects and $a:K\to L$ a map of cochain complexes indexed by $\mathbb N$. Write $\tilde K$ for the extension by zero of $K$ to $\mathbb Z$ and $\tilde a$ for the extension of $a$. The isomorphisms $F(\tilde K)\cong\widetilde{F(K)}$ are natural: $F(\tilde a)$ followed by the isomorphism for $L$ equals the isomorphism for $K$ followed by $\widetilde{F(a)}$.
--
--   **Formalization Note.** The extension of maps is Mathlib's `HomologicalComplex.extendMap` along `ComplexShape.embeddingUpNat`; the isomorphisms are those of `ExtendFunctor`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of the comparison between an additive functor and extension by zero from $\mathbb N$ to $\mathbb Z$ -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
  {K L : CochainComplex C ℕ} (a : K ⟶ L)

theorem mapExtendIso_naturality :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (extendMap a ComplexShape.embeddingUpNat) ≫ (mapExtendIso F L).hom =
      (mapExtendIso F K).hom ≫ extendMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map a) ComplexShape.embeddingUpNat := by
  ext i : 1
  cases i with
  | ofNat i =>
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, mapExtendIso,
      Hom.isoOfComponents_hom_f, mapExtendComponent, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom]
    rw [extendMap_f a ComplexShape.embeddingUpNat (i := i) (by rfl),
      extendMap_f ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map a)
        ComplexShape.embeddingUpNat (i := i) (by rfl)]
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Functor.mapHomologicalComplex_map_f]
    simp only [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  | negSucc i =>
    exact (F.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat (.negSucc i)
      (by intro n; simp))).eq_of_src _ _

end WeilConjectures.CurveTrace


