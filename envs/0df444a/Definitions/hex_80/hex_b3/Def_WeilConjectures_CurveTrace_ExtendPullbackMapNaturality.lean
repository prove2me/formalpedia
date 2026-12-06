-- Prove2me | Definitions.hex_80.hex_b3.Def_WeilConjectures_CurveTrace_ExtendPullbackMapNaturality
-- name    : WeilConjectures_CurveTrace_ExtendPullbackMapNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:32.85562+00:00
-- url     : https://prove2.me/theorems/80b369af-6bf6-5595-a3e9-fe66aba9ac2a
-- title:
--   Extension by zero of complexes commutes with a natural transformation
-- statement:
--   For a natural transformation $\alpha:R\to R'$ of additive functors and a complex $K$ indexed by $\mathbb N$, extending $K$ by zero to a $\mathbb Z$-indexed complex is compatible with $\alpha$ and with a given map of complexes: the square relating `mapExtendIso` on both sides commutes (`mapExtendIso_pullbackMap`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality
import Theorems.hex_99.hex_7e.Thm_WeilConjectures_CurveTrace_mapExtendIso_comp_hom
import Theorems.hex_e0.hex_26.Thm_WeilConjectures_CurveTrace_mapExtendIso_transformation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero of complexes commutes with a natural transformation -/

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

theorem mapExtendIso_pullbackMap :
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
        (K.extend ComplexShape.embeddingUpNat) ≫
      (R.mapHomologicalComplex (ComplexShape.up ℤ)).map (mapExtendIso T K).hom ≫
      (R.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (extendMap b ComplexShape.embeddingUpNat) ≫ (mapExtendIso R L).hom =
    (mapExtendIso S K).hom ≫ extendMap
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K ≫
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).map b) ComplexShape.embeddingUpNat := by
  rw [mapExtendIso_naturality R b]
  have hc := congrArg (fun z =>
      (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
        (K.extend ComplexShape.embeddingUpNat) ≫ z ≫ extendMap
          ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map b) ComplexShape.embeddingUpNat)
    (mapExtendIso_comp_hom T R K)
  simp only [Category.assoc] at hc
  rw [← hc, ← Category.assoc, mapExtendIso_transformation α K, Category.assoc,
    ← extendMap_comp]

end WeilConjectures.CurveTrace


