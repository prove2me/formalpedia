-- Prove2me | Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
-- name    : FiniteFields_Etale_FiniteCoefficientTowers
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T15:11:49.609968+00:00
-- url     : https://prove2.me/theorems/de63e430-0662-5633-bed4-774a54ada10d
-- title:
--   The tower of finite ℓ-adic coefficients Z/ℓ^(n+1) and its constant étale sheaves
-- statement:
--   Let $\ell$ be a prime. The reduction maps $\mathbb Z/\ell^{n+1}\to\mathbb Z/\ell^{m+1}$ ($m\le n$, `finiteEllAdicReduction`) compose and are the identity for $m=n$; hence `finiteEllAdicCoefficientSystem ℓ`: the inverse system $n\mapsto\mathbb Z/\ell^{n+1}$ as a functor $\mathbb N^{\mathrm{op}}\to\mathbf{Ab}$. For a scheme $X$: `smallEtaleFiniteCoefficientSheaf X ℓ n` is the constant sheaf $\mathbb Z/\ell^{n+1}$ on the small étale site of $X$, and `smallEtaleFiniteCoefficientSystem X ℓ` the corresponding tower of constant étale sheaves. Complement of the published `FiniteFields_Etale_FiniteCoefficients`.
-- source:
--   Standard (finite ℓ-adic coefficient systems). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The tower of finite ℓ-adic coefficients Z/ℓ^(n+1) and its constant étale sheaves -/

noncomputable section

open CategoryTheory

namespace FiniteFields.Etale

open AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency.types false

theorem finiteEllAdicReduction_comp (ell : ℕ) [Fact ell.Prime] {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) :
    finiteEllAdicReduction ell hmn ≫ finiteEllAdicReduction ell hlm =
      finiteEllAdicReduction ell (hlm.trans hmn) := by
  apply AddCommGrpCat.hom_ext
  exact congrArg RingHom.toAddMonoidHom <|
    ZMod.castHom_comp
      (pow_dvd_pow ell (Nat.add_le_add_right hlm 1))
      (pow_dvd_pow ell (Nat.add_le_add_right hmn 1))

private theorem finiteEllAdicReduction_refl (ell n : ℕ) [Fact ell.Prime] :
    finiteEllAdicReduction ell (le_refl n) = 𝟙 (finiteEllAdicCoefficientGroup ell n) := by
  apply AddCommGrpCat.hom_ext
  exact congrArg RingHom.toAddMonoidHom ZMod.castHom_self

/-- The inverse system `n ↦ ℤ/ℓ^(n+1)` of abelian groups. -/
def finiteEllAdicCoefficientSystem (ell : ℕ) [Fact ell.Prime] : ℕᵒᵖ ⥤ Ab where
  obj n := finiteEllAdicCoefficientGroup ell n.unop
  map f := finiteEllAdicReduction ell (le_of_op_hom f)
  map_id n := finiteEllAdicReduction_refl ell n.unop
  map_comp f g := (finiteEllAdicReduction_comp ell (le_of_op_hom g) (le_of_op_hom f)).symm

/-- The constant sheaf `ℤ/ℓ^(n+1)` on the small étale site. -/
def smallEtaleFiniteCoefficientSheaf (X : Scheme.{u}) (ell n : ℕ) [Fact ell.Prime] :
    SmallEtaleAbelianSheaf X :=
  (constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj <|
    AddCommGrpCat.uliftFunctor.{u + 1, 0}.obj (finiteEllAdicCoefficientGroup ell n)

/-- The tower of constant sheaves `ℤ/ℓ^(n+1)` on the small étale site. -/
def smallEtaleFiniteCoefficientSystem (X : Scheme.{u}) (ell : ℕ) [Fact ell.Prime] :
    ℕᵒᵖ ⥤ SmallEtaleAbelianSheaf X :=
  finiteEllAdicCoefficientSystem ell ⋙ AddCommGrpCat.uliftFunctor.{u + 1, 0} ⋙
    constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}

end FiniteFields.Etale


