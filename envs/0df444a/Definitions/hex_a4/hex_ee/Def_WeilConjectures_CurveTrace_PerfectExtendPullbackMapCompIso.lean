-- Prove2me | Definitions.hex_a4.hex_ee.Def_WeilConjectures_CurveTrace_PerfectExtendPullbackMapCompIso
-- name    : WeilConjectures_CurveTrace_PerfectExtendPullbackMapCompIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:48.106241+00:00
-- url     : https://prove2.me/theorems/a4eeb55a-f19e-57fc-8b7b-af87dd85604a
-- title:
--   Extension by zero from $\mathbb N$-indexed to $\mathbb Z$-indexed complexes commutes with a pullback-type map of functors
-- statement:
--   Let $\mathcal C$, $\mathcal D$, $\mathcal E$ be preadditive categories with zero objects, $S\colon\mathcal C\to\mathcal E$, $T\colon\mathcal C\to\mathcal D$, $R\colon\mathcal D\to\mathcal E$ additive functors and $\alpha\colon S\to T\,;R$ a natural transformation. Let $K$ be a cochain complex in $\mathcal C$ indexed by $\mathbb N$, $L$ one in $\mathcal D$, and $b\colon T(K)\to L$ a morphism. For a complex $K$ indexed by $\mathbb N$, write $K^{\mathbb Z}$ for its extension by zero to a complex indexed by $\mathbb Z$; for an additive functor $F$ there is a canonical isomorphism `mapExtendIso F K` $\colon F(K^{\mathbb Z})\cong F(K)^{\mathbb Z}$.
--
--   The file proves one statement.
--
--   - `mapExtendIso_pullbackMap_compIso`: the map $S(K^{\mathbb Z})\to R(L^{\mathbb Z})$ built degreewise from $\alpha$, the isomorphism $R(T(K^{\mathbb Z}))\cong R(T(K)^{\mathbb Z})$ and $R(b^{\mathbb Z})$, followed by $R(L^{\mathbb Z})\cong R(L)^{\mathbb Z}$, equals $S(K^{\mathbb Z})\cong S(K)^{\mathbb Z}$ followed by the extension by zero of the $\mathbb N$-indexed map $S(K)\to R(T(K))\to R(L)$ built from $\alpha$ and $R(b)$.
--
--   **Formalization Note.** Extension is `HomologicalComplex.extend` along `ComplexShape.embeddingUpNat`. Both sides contain the inverse of `Functor.mapHomologicalComplexCompIso` for the identity isomorphism of $T\,;R$, which identifies $(T;R)$ applied to a complex with $R$ applied to $T$ of it.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_e4.hex_7f.Def_WeilConjectures_CurveTrace_ExtendPullbackMapCompIso
import Definitions.hex_80.hex_b3.Def_WeilConjectures_CurveTrace_ExtendPullbackMapNaturality
set_option autoImplicit false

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


theorem _root_.WeilConjectures.CurveTrace.mapExtendIso_pullbackMap_compIso :
    ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
          (K.extend ComplexShape.embeddingUpNat) ≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R)) (ComplexShape.up ℤ)).app
          (K.extend ComplexShape.embeddingUpNat)).inv ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.mapExtendIso T K).hom ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extendMap b ComplexShape.embeddingUpNat)) ≫ (WeilConjectures.CurveTrace.mapExtendIso R L).hom =
    (WeilConjectures.CurveTrace.mapExtendIso S K).hom ≫ extendMap
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K ≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R)) (ComplexShape.up ℕ)).app K).inv ≫
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).map b) ComplexShape.embeddingUpNat := by
  have h := WeilConjectures.CurveTrace.mapExtendIso_pullbackMap S T R α K L b
  rw [WeilConjectures.CurveTrace.mapComplexComp_refl_inv_preadditive, WeilConjectures.CurveTrace.mapComplexComp_refl_inv_preadditive]
  erw [Category.id_comp, Category.id_comp]
  simpa only [Category.assoc] using h

end WeilConjectures.CurveTrace

end


