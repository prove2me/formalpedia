-- Prove2me | Definitions.hex_f1.hex_70.Def_WeilConjectures_CurveTrace_MappedHomotopyConjugation
-- name    : WeilConjectures_CurveTrace_MappedHomotopyConjugation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:52.274053+00:00
-- url     : https://prove2.me/theorems/f170d56e-404c-560e-acba-cb1b3b1a3527
-- title:
--   Conjugating a homotopy of composites by isomorphisms, before and after an additive functor
-- statement:
--   Let $u:K\to L$, $c:K\to R$, $d:L\to S$, $v:R\to S$ be maps of homological complexes (any complex shape) in a preadditive category, with a homotopy $h:u\circ d\simeq c\circ v$ (diagrammatic order), and isomorphisms $p:P\cong R$, $q:Q\cong S$.
--
--   - A homotopy between $u\,(d\,q^{-1})$ and $(c\,p^{-1})(p\,v\,q^{-1})$, obtained from $h$ by composing with $q^{-1}$.
--   - The same after an additive functor $F$: with $p:P\cong F(R)$ and $q:Q\cong F(S)$, a homotopy between $F(u)(F(d)q^{-1})$ and $(F(c)p^{-1})(p\,F(v)\,q^{-1})$.
--
--   These are constructions of homotopies (data), not mere statements of existence.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Homotopy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Conjugating a homotopy of composites by isomorphisms, before and after an additive functor -/

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

/-- From a homotopy `u ≫ d ∼ c ≫ v`, the homotopy obtained by composing with the inverse of an isomorphism `q` and inserting `p.inv ≫ p.hom`. -/
def homotopy_conjugate {E : Type*} [Category* E] [Preadditive E]
    {I : Type*} {s : ComplexShape I} {K L R S P Q : HomologicalComplex E s}
    (u : K ⟶ L) (c : K ⟶ R) (d : L ⟶ S) (v : R ⟶ S)
    (p : P ≅ R) (q : Q ≅ S) (h : Homotopy (u ≫ d) (c ≫ v)) :
    Homotopy (u ≫ (d ≫ q.inv)) ((c ≫ p.inv) ≫ (p.hom ≫ v ≫ q.inv)) := by
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h.compRight q.inv

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive] {I : Type*} {s : ComplexShape I}
  {K L R S : HomologicalComplex C s} {P Q : HomologicalComplex D s}
  (u : K ⟶ L) (c : K ⟶ R) (d : L ⟶ S) (v : R ⟶ S)
  (p : P ≅ (F.mapHomologicalComplex s).obj R)
  (q : Q ≅ (F.mapHomologicalComplex s).obj S)
  (h : Homotopy (u ≫ d) (c ≫ v))

/-- The image under an additive functor of a homotopy `u ≫ d ∼ c ≫ v`, conjugated by isomorphisms onto the images of the target complexes. -/
def mappedHomotopy_conjugate :
    Homotopy
      ((F.mapHomologicalComplex s).map u ≫ ((F.mapHomologicalComplex s).map d ≫ q.inv))
      (((F.mapHomologicalComplex s).map c ≫ p.inv) ≫
        (p.hom ≫ (F.mapHomologicalComplex s).map v ≫ q.inv)) := by
  simpa only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc] using
    (F.mapHomotopy h).compRight q.inv

end WeilConjectures.CurveTrace


