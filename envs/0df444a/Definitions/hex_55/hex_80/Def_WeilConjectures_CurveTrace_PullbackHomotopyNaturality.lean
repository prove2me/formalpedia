-- Prove2me | Definitions.hex_55.hex_80.Def_WeilConjectures_CurveTrace_PullbackHomotopyNaturality
-- name    : WeilConjectures_CurveTrace_PullbackHomotopyNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T05:07:02.566504+00:00
-- url     : https://prove2.me/theorems/55808460-07fb-4ccd-a328-27c5ed7c3049
-- title:
--   A homotopy between two composites of cochain maps stays a homotopy after applying an additive functor and a natural transformation
-- statement:
--   Let $S:\mathcal C\to\mathcal E$, $T:\mathcal C\to\mathcal D$, $R:\mathcal D\to\mathcal E$ be additive functors between preadditive categories, and $\alpha:S\Rightarrow R\circ T$ a natural transformation between the induced functors on cochain complexes indexed by $\mathbb Z$. Let $K,P$ be cochain complexes in $\mathcal C$ and $L,H,Q$ in $\mathcal D$, with an isomorphism $e:T(K)\cong L$ and cochain maps $b:L\to H$, $c:K\to P$, $d:H\to Q$, $a:T(P)\to Q$, and a homotopy
--   $$b\,d\;\simeq\;e^{-1}\,T(c)\,a\qquad(\text{maps }L\to Q,\ \text{composition written left to right}).$$
--   Then applying $R$, composing with $\alpha_K$ and using the naturality of $\alpha$ gives a homotopy
--   $$\alpha_K\,R(e)\,R(b)\,R(d)\;\simeq\;S(c)\,\alpha_P\,R(a)\qquad(\text{maps }S(K)\to R(Q)).$$
--   The same holds when $\alpha$ is induced by a natural transformation $\beta:S\Rightarrow R\circ T$ of the functors themselves, composed with the comparison $(R\circ T)(-)\cong R(T(-))$ of Mathlib (`Functor.mapHomologicalComplexCompIso` of the identity).
--
--   **Formalization Note.** Both results are definitions of type `Homotopy …` (homotopies are data in Mathlib).
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A homotopy between two composites of cochain maps stays a homotopy after applying an additive functor and a natural transformation -/

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (S : C ⥤ E) (T : C ⥤ D) (R : D ⥤ E) [S.Additive] [T.Additive] [R.Additive]
  (α : S.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    T.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ R.mapHomologicalComplex (ComplexShape.up ℤ))
  {K P : CochainComplex C ℤ} {L H Q : CochainComplex D ℤ}
  (e : (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅ L)
  (b : L ⟶ H) (c : K ⟶ P) (d : H ⟶ Q)
  (a : (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶ Q)
  (h : Homotopy (b ≫ d)
    (e.inv ≫ (T.mapHomologicalComplex (ComplexShape.up ℤ)).map c ≫ a))

/-- The homotopy `α_K ≫ R(e) ≫ R(b) ≫ R(d) ≃ S(c) ≫ α_P ≫ R(a)` deduced from a homotopy `b ≫ d ≃ e⁻¹ ≫ T(c) ≫ a` by applying `R` and the naturality of `α`. -/
def pullbackHomotopy_sections_square :
    Homotopy
      ((α.app K ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map e.hom ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map b) ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map d)
      ((S.mapHomologicalComplex (ComplexShape.up ℤ)).map c ≫
        α.app P ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map a) := by
  have ht := (R.mapHomotopy (h.compLeft e.hom)).compLeft (α.app K)
  simp only [Functor.map_comp, Iso.hom_inv_id_assoc] at ht
  have hn := α.naturality c
  dsimp only [Functor.comp_map] at hn
  have he : α.app K ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map c) ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map a =
      (S.mapHomologicalComplex (ComplexShape.up ℤ)).map c ≫ α.app P ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map a := by
    rw [← Category.assoc, ← hn, Category.assoc]
  simpa only [Category.assoc] using ht.trans (Homotopy.ofEq he)

/-- The same homotopy when `α` comes from a natural transformation `S ⟶ T ⋙ R` of functors, through Mathlib's comparison isomorphism for composite functors. -/
def pullbackHomotopy_sections_square_native
    (β : S ⟶ T ⋙ R) :
    Homotopy
      (((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app K ≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R))
          (ComplexShape.up ℤ)).app K).inv ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map e.hom ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map b) ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map d)
      ((S.mapHomologicalComplex (ComplexShape.up ℤ)).map c ≫
        ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ)).app P ≫
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R))
            (ComplexShape.up ℤ)).app P).inv ≫
          (R.mapHomologicalComplex (ComplexShape.up ℤ)).map a)) := by
  have ht := pullbackHomotopy_sections_square S T R
    (NatTrans.mapHomologicalComplex β (ComplexShape.up ℤ) ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R)) (ComplexShape.up ℤ)).inv)
    e b c d a h
  simpa only [NatTrans.comp_app, Iso.app_inv, Category.assoc] using ht

end WeilConjectures.CurveTrace


