-- Prove2me | Definitions.hex_cc.hex_b2.Def_WeilConjectures_CurveTrace_CurveTraceGenericMultiplicities
-- name    : WeilConjectures_CurveTrace_CurveTraceGenericMultiplicities
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:27.966384+00:00
-- url     : https://prove2.me/theorems/ccb2d78e-2316-5047-b706-d66eae83cfbc
-- title:
--   Generic multiplicities of the irreducible components of a scheme
-- statement:
--   For a scheme $X$ and an irreducible component $Z$ with generic point $\eta$, the **generic multiplicity** of $Z$ is the length of the local ring $\mathcal O_{X,\eta}$ as a module over itself (as a natural number; it is $0$ if the length is infinite). When $X$ has finitely many components, `genericMultiplicitySum X n` is the additive map $(\mathbb Z/n)^{\{\text{components}\}}\to\mathbb Z/n$, $a\mapsto\sum_Z m_Z\,a_Z$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3.3–1.1.3.4, p. 306; Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.60.5 (tag 00KH), p. 141. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic multiplicities of the irreducible components of a scheme -/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry

universe u

namespace WeilConjectures.CurveTrace

/-- The length of the local ring of `X` at the generic point of the irreducible component `i`, as a natural number (`0` when the length is infinite). -/
def genericMultiplicity (X : Scheme.{u}) (i : irreducibleComponents X) : ℕ :=
  (Module.length (X.presheaf.stalk i.property.1.genericPoint)
    (X.presheaf.stalk i.property.1.genericPoint)).toNat

/-- For finitely many irreducible components, the additive map `(components → ZMod n) → ZMod n` sending `a` to `∑ i, genericMultiplicity X i * a i`. -/
def genericMultiplicitySum (X : Scheme.{u}) [componentsFinite : Fintype (irreducibleComponents X)]
    (n : ℕ) : (irreducibleComponents X → ZMod n) →+ ZMod n where
  toFun a := ∑ i, (genericMultiplicity X i : ZMod n) * a i
  map_zero' := by simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  map_add' a b := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

end WeilConjectures.CurveTrace


