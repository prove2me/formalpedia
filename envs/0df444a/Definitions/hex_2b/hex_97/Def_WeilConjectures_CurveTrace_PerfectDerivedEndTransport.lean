-- Prove2me | Definitions.hex_2b.hex_97.Def_WeilConjectures_CurveTrace_PerfectDerivedEndTransport
-- name    : WeilConjectures_CurveTrace_PerfectDerivedEndTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:42.965928+00:00
-- url     : https://prove2.me/theorems/2b972cba-2a4a-58fc-a185-0f451968e203
-- title:
--   Transporting an endomorphism of a complex along a homotopy equivalence commutes in the derived category
-- statement:
--   Let $e:P\simeq K$ be a homotopy equivalence of cochain complexes (indexed by $\mathbb Z$) in an abelian category with derived category, and $\varphi$ an endomorphism of $K$. In $D(\mathcal D)$, the transported endomorphism $e\varphi e^{-1}$ of $P$ and $\varphi$ are intertwined by $e$: $Q(e\varphi e^{-1})\,Q(e)=Q(e)\,Q(\varphi)$. The same holds after applying an additive functor $F$ to the complexes.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.QuasiIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transporting an endomorphism of a complex along a homotopy equivalence commutes in the derived category -/

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
  {P K : CochainComplex D ℤ} (e : HomotopyEquiv P K) (φ : End K)

theorem derived_transportEnd_square :
    DerivedCategory.Q.map (e.hom ≫ φ ≫ e.inv) ≫ DerivedCategory.Q.map e.hom =
      DerivedCategory.Q.map e.hom ≫ DerivedCategory.Q.map φ := by
  have he := DerivedCategory.Q_map_eq_of_homotopy D e.homotopyInvHomId
  simp only [Functor.map_comp] at he
  simp only [Functor.map_comp, Category.assoc]
  rw [he, CategoryTheory.Functor.map_id, Category.comp_id]

variable {C : Type*} [Category* C] [Preadditive C]
  (F : C ⥤ D) [F.Additive] {P' K' : CochainComplex C ℤ}
  (e' : HomotopyEquiv P' K') (φ' : End K')

theorem derived_map_transportEnd_square :
    DerivedCategory.Q.map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (e'.hom ≫ φ' ≫ e'.inv)) ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map e'.hom) =
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map e'.hom) ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ') := by
  simpa only [Functor.mapHomotopyEquiv, Functor.map_comp] using
    derived_transportEnd_square (F.mapHomotopyEquiv e')
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ')

end WeilConjectures.CurveTrace


