-- Prove2me | Definitions.hex_e4.hex_7f.Def_WeilConjectures_CurveTrace_ExtendPullbackMapCompIso
-- name    : WeilConjectures_CurveTrace_ExtendPullbackMapCompIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:34:19.077139+00:00
-- url     : https://prove2.me/theorems/e47fa4c5-f4d7-4211-bd07-1910317dc23f
-- title:
--   The composition isomorphism of mapped complexes attached to the identity of a composite functor is the identity
-- statement:
--   Let $T:\mathcal C\to\mathcal D$ and $R:\mathcal D\to\mathcal E$ be additive functors between preadditive categories and $K$ a homological complex in $\mathcal C$ of any shape. The comparison isomorphism $(R\circ T)(K)\cong(R\circ T)(K)$ that Mathlib attaches to the identity isomorphism of $R\circ T$ (`Functor.mapHomologicalComplexCompIso`) has inverse the identity.
--
--   **Formalization Note.** A single theorem, used to remove these isomorphisms for abstract functors (where it is cheap) before specializing to concrete ones.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The composition isomorphism of mapped complexes attached to the identity of a composite functor is the identity -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  (S : C ⥤ E) (T : C ⥤ D) (R : D ⥤ E) [S.Additive] [T.Additive] [R.Additive]
  (α : S ⟶ T ⋙ R) (K : CochainComplex C ℕ) (L : CochainComplex D ℕ)
  (b : (T.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶ L)

omit [HasZeroObject C] [HasZeroObject D] [HasZeroObject E] [S.Additive] in

theorem mapComplexComp_refl_inv_preadditive {I : Type*} {c : ComplexShape I}
    (K : HomologicalComplex C c) :
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R)) c).app K).inv =
      𝟙 (((T ⋙ R).mapHomologicalComplex c).obj K) := by
  ext i
  simp [Functor.mapHomologicalComplexCompIso]
  rfl

end WeilConjectures.CurveTrace


