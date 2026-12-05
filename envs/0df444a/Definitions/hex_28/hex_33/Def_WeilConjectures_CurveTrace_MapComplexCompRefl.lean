-- Prove2me | Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl
-- name    : WeilConjectures_CurveTrace_MapComplexCompRefl
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T23:29:20.878788+00:00
-- url     : https://prove2.me/theorems/28336fb7-d069-45b1-97e6-e2e100726712
-- title:
--   The comparison isomorphism for the composite of two additive functors on complexes, at the identity, is the identity
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ and $G:\mathcal D\to\mathcal E$ be additive functors between preadditive categories and $K$ a homological complex in $\mathcal C$ of any shape. The isomorphism $(F\circ G)(K)\cong(F\circ G)(K)$ that Mathlib attaches to the identity isomorphism of $F\circ G$ (through `Functor.mapHomologicalComplexCompIso`) has inverse equal to the identity of $(F\circ G)(K)$.
--
--   **Formalization Note.** A single theorem, used to simplify composites of comparison isomorphisms.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The comparison isomorphism for the composite of two additive functors on complexes, at the identity, is the identity -/

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

theorem mapComplexComp_refl_inv {I : Type*} {c : ComplexShape I} (K : HomologicalComplex C c) :
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K).inv =
      𝟙 (((F ⋙ G).mapHomologicalComplex c).obj K) := by
  ext i
  simp [Functor.mapHomologicalComplexCompIso]
  rfl

end WeilConjectures.CurveTrace


