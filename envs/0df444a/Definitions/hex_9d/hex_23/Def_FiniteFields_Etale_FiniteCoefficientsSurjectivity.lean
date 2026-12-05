-- Prove2me | Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
-- name    : FiniteFields_Etale_FiniteCoefficientsSurjectivity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:10:44.663968+00:00
-- url     : https://prove2.me/theorems/9d231bbb-7e6b-4d11-a4f1-5c848974d1b2
-- title:
--   Surjectivity of reduction between finite ℓ-adic coefficient groups
-- statement:
--   Let $\ell$ be a prime and $m\le n$. The reduction map $\mathbb Z/\ell^{n+1}\to\mathbb Z/\ell^{m+1}$ between the finite $\ell$-adic coefficient groups is surjective.
--
--   This bundle contains only this statement. It complements the bundle `FiniteFields_Etale_FiniteCoefficients`, which is not modified.
-- source:
--   Elementary; Mathlib, `ZMod.castHom_surjective`. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity of reduction between finite ℓ-adic coefficient groups -/

noncomputable section

open CategoryTheory

namespace FiniteFields.Etale

open AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem finiteEllAdicReduction_surjective (ell : ℕ) [Fact ell.Prime] {m n : ℕ}
    (h : m ≤ n) : Function.Surjective (finiteEllAdicReduction ell h) :=
  ZMod.castHom_surjective (pow_dvd_pow ell (Nat.add_le_add_right h 1))

end FiniteFields.Etale


