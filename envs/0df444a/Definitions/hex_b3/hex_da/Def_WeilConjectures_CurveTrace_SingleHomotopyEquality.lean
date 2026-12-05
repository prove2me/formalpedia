-- Prove2me | Definitions.hex_b3.hex_da.Def_WeilConjectures_CurveTrace_SingleHomotopyEquality
-- name    : WeilConjectures_CurveTrace_SingleHomotopyEquality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:28:59.851184+00:00
-- url     : https://prove2.me/theorems/b3da60c3-c321-4ad8-93a3-4f62a9c010c5
-- title:
--   Homotopic maps from a complex concentrated in degree 0 to a complex in nonnegative degrees are equal
-- statement:
--   Let $\mathcal C$ be an abelian category, $A$ an object and $L$ a cochain complex indexed by $\mathbb Z$ with $L^i=0$ for $i<0$ (strictly). Two maps $f,g:A[0]\to L$ that are homotopic are equal: the homotopy would go through $L^{-1}=0$.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Homotopic maps from a complex concentrated in degree 0 to a complex in nonnegative degrees are equal -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] {A : C}
  {L : CochainComplex C ℤ} [L.IsStrictlyGE 0]
  {f g : (CochainComplex.singleFunctor C 0).obj A ⟶ L}

theorem single_homotopy_eq (h : Homotopy f g) : f = g := by
  apply HomologicalComplex.from_single_hom_ext
  have hc := h.comm 0
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)] at hc
  have hz : IsZero (L.X (-1)) := L.isZero_of_isStrictlyGE 0 (-1) (by decide)
  rw [hz.eq_of_tgt (h.hom 0 (-1)) 0] at hc
  simpa only [CochainComplex.singleFunctor_obj_d, zero_comp, zero_add] using hc

end WeilConjectures.CurveTrace


