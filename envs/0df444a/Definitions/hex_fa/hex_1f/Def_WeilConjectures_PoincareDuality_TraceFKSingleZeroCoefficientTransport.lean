-- Prove2me | Definitions.hex_fa.hex_1f.Def_WeilConjectures_PoincareDuality_TraceFKSingleZeroCoefficientTransport
-- name    : WeilConjectures_PoincareDuality_TraceFKSingleZeroCoefficientTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:46.354075+00:00
-- url     : https://prove2.me/theorems/fa1f643f-898c-5935-8562-78e6254a259a
-- title:
--   An additive functor applied to an object placed in degree zero
-- statement:
--   For an additive functor $F$ between preadditive categories with zero objects, an object $X$ and $f:F(X)\to Y$: transporting $f$ through the identifications of the degree-$0$ term of the complexes $X[0]$ and $F(X)[0]$ (indexed by $\mathbb N$) and the comparison $F(X[0])\cong F(X)[0]$ gives back $f$ (`singleZero_coefficient_transport`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Additive

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An additive functor applied to an object placed in degree zero -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.PoincareDuality.TraceFK

theorem singleZero_coefficient_transport
    {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [HasZeroObject A] [HasZeroObject B]
    (F : A ⥤ B) [F.Additive] (X : A) {Y : B} (f : F.obj X ⟶ Y) :
    (singleObjXSelf (.up ℕ) 0 (F.obj X)).inv ≫
      (((singleMapHomologicalComplex F (.up ℕ) 0).inv.app X).f 0 ≫ f) = f := by
  rw [singleMapHomologicalComplex_inv_app_self]
  simp only [CochainComplex.single₀ObjXSelf, Iso.refl_inv, Iso.refl_hom,
    CategoryTheory.Functor.map_id, Category.id_comp]
  change (𝟙 (F.obj X)) ≫ ((𝟙 (F.obj X)) ≫ F.map (𝟙 X)) ≫ f = f
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]

end WeilConjectures.PoincareDuality.TraceFK


