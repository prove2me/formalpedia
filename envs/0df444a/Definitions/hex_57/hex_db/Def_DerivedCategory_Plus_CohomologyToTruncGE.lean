-- Prove2me | Definitions.hex_57.hex_db.Def_DerivedCategory_Plus_CohomologyToTruncGE
-- name    : DerivedCategory_Plus_CohomologyToTruncGE
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:43:41.87518+00:00
-- url     : https://prove2.me/theorems/57db7044-62a8-5b35-b1a5-e5d31ef25936
-- title:
--   The comparison $H^q(K)[-q]\to\tau_{\ge q}K$ in $D^+$
-- statement:
--   Let $\mathcal A$ be an abelian category and $q\in\mathbb Z$. On the bounded-below derived category $D^+(\mathcal A)$ with its canonical t-structure:
--
--   - `cohomologyToTruncGE q`: the natural transformation $H^q(-)[-q]\to\tau_{\ge q}$;
--   - `cohomologySliceNatIso q`: the natural isomorphism $\tau_{\ge q}\tau_{\le q}K\cong H^q(K)[-q]$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Remark 12.4 (tag 08J5), p. 42. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_49.hex_0b.Def_DerivedCategory_Plus_TruncGETruncLEHomologyIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The comparison $H^q(K)[-q]\to\tau_{\ge q}K$ in $D^+$ -/

set_option autoImplicit false

noncomputable section

universe u v w

open CategoryTheory

/-- The natural map from `H^q(K)[-q]` to the truncation `τ_{≥ q} K`. -/
def DerivedCategory.Plus.cohomologyToTruncGE
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (q : ℤ) :
    DerivedCategory.Plus.homologyFunctor A q ⋙ DerivedCategory.Plus.singleFunctor A q ⟶
      DerivedCategory.Plus.TStructure.t.truncGE q := by
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  exact (DerivedCategory.Plus.truncGETruncLEHomologyIso (A := A) q).inv ≫
    Functor.whiskerRight (t.truncLEι q) (t.truncGE q) ≫
    (Functor.leftUnitor (t.truncGE q)).hom

/-- The natural isomorphism `τ_{≥ q} τ_{≤ q} K ≅ H^q(K)[-q]`. -/
def DerivedCategory.Plus.cohomologySliceNatIso
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (q : ℤ) :
    DerivedCategory.Plus.TStructure.t.truncLE q ⋙
        DerivedCategory.Plus.TStructure.t.truncGE q ≅
      DerivedCategory.Plus.homologyFunctor A q ⋙
        DerivedCategory.Plus.singleFunctor A q := by
  exact DerivedCategory.Plus.truncGETruncLEHomologyIso (A := A) q


