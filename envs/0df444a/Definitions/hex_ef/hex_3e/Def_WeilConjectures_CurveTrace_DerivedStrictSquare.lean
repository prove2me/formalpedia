-- Prove2me | Definitions.hex_ef.hex_3e.Def_WeilConjectures_CurveTrace_DerivedStrictSquare
-- name    : WeilConjectures_CurveTrace_DerivedStrictSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:48.788293+00:00
-- url     : https://prove2.me/theorems/ef3ed089-dc28-551a-a1b6-ea63b7388852
-- title:
--   A square in the bounded-below derived category, read on representing complexes
-- statement:
--   Let $\mathcal C$ be an abelian category with derived category, $K,L$ bounded-below cochain complexes, and $A,B$ objects of $D^+(\mathcal C)$ with isomorphisms $i_A:A\cong K$, $i_B:B\cong L$ (in $D^+(\mathcal C)$, $K$ and $L$ seen through the homotopy category). Let $a:A\to B$ and let $b:K\to L$ be a morphism of complexes with $a\circ i_B=i_A\circ b$ in $D^+(\mathcal C)$ (diagrammatic order: $a$ then $i_B$ equals $i_A$ then the class of $b$).
--
--   Then the same square commutes in $D(\mathcal C)$ after the inclusion $D^+(\mathcal C)\to D(\mathcal C)$ and the canonical identification of the two localization functors: $a$ followed by $i_B$ equals $i_A$ followed by $Q(b)$.
--
--   **Formalization Note.** The identification is Mathlib's `DerivedCategory.quotientCompQhIso`. The file also declares section variables for a commutative-square lemma that no declaration uses; they carry no statement.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A square in the bounded-below derived category, read on representing complexes -/

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {K L : CochainComplex.Plus C} {A B : DerivedCategory.Plus C}
  (iA : A ≅ DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj K))
  (iB : B ≅ DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj L))
  (a : A ⟶ B) (b : K ⟶ L)
  (h : a ≫ iB.hom = iA.hom ≫ DerivedCategory.Plus.Qh.map
    ((HomotopyCategory.Plus.quotient C).map b))

include h in
theorem derived_strict_square :
    DerivedCategory.Plus.ι.map a ≫
      (DerivedCategory.Plus.ι.mapIso iB ≪≫ (DerivedCategory.quotientCompQhIso C).app L.obj).hom =
    (DerivedCategory.Plus.ι.mapIso iA ≪≫ (DerivedCategory.quotientCompQhIso C).app K.obj).hom ≫
      DerivedCategory.Q.map b.hom := by
  have hm := congrArg (fun z => DerivedCategory.Plus.ι.map z) h
  simp only [Functor.map_comp] at hm
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, hm, Category.assoc]
  change DerivedCategory.Plus.ι.map iA.hom ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map b.hom) ≫
        (DerivedCategory.quotientCompQhIso C).hom.app L.obj = _
  rw [DerivedCategory.quotientCompQhIso_hom_naturality]
  simp only [Category.assoc]
  rfl

variable {D : Type*} [Category* D] {DA DB A₀ B₀ A₁ B₁ : D}
  (cA : DA ⟶ A₀) (cB : DB ⟶ B₀) (d : DA ⟶ DB) (u : A₀ ⟶ B₀)
  (eA : A₁ ≅ A₀) (eB : B₁ ≅ B₀) (v : A₁ ⟶ B₁)
  (hd : d ≫ cB = cA ≫ u) (hv : v ≫ eB.hom = eA.hom ≫ u)

end WeilConjectures.CurveTrace


