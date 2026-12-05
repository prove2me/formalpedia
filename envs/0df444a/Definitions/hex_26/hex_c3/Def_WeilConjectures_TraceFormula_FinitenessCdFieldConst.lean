-- Prove2me | Definitions.hex_26.hex_c3.Def_WeilConjectures_TraceFormula_FinitenessCdFieldConst
-- name    : WeilConjectures_TraceFormula_FinitenessCdFieldConst
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:34.684204+00:00
-- url     : https://prove2.me/theorems/26c3e293-0cf3-59f6-a497-1e1d9e9d6bca
-- title:
--   Constant sheaves on a one-point scheme
-- statement:
--   For a scheme $X$ whose underlying space is a point $x_0$, the sheaf `LC A` of locally constant functions is evaluated at $x_0$ (`lcHomAt`), and the cokernel of `LC B → LC A` induced by $f:B\to A$ is `LC` of the cokernel (`cokernelLCIso`).
-- source:
--   Auxiliary material of this formalization (finiteness of étale cohomology), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant sheaves on a one-point scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X : Scheme.{u}} {A B : Ab.{u + 1}}

abbrev toLCf {U : X.Etale} (s : ToType ((LC (X := X) A).obj.obj (op U))) :
    LocallyConstant U.left (ToType A) := s

def lcHomAt (x₀ : X) (φ : LC (X := X) B ⟶ LC A) : B ⟶ A :=
  AddCommGrpCat.ofHom
    { toFun := fun b ↦ toLCf (φ.hom.app (op (termObj X)) (LocallyConstant.const _ b)) x₀
      map_zero' := by
        have : (LocallyConstant.const (termObj X).left (0 : ToType B)) = 0 := rfl
        rw [this, map_zero]
        rfl
      map_add' := fun a b ↦ by
        have : (LocallyConstant.const (termObj X).left (a + b : ToType B)) =
            LocallyConstant.const _ a + LocallyConstant.const _ b := rfl
        rw [this, map_add]
        rfl }

def cokernelLCIso (f : B ⟶ A) : cokernel (LCmap (X := X) f) ≅ LC (cokernel f) := by
  let C := constantSheaf (Scheme.smallEtaleTopology X) Ab.{u + 1}
  have : PreservesColimitsOfSize.{0, 0} C :=
    (constantSheafAdj (Scheme.smallEtaleTopology X) Ab.{u + 1} (termIsTerminal X)).leftAdjoint_preservesColimits
  exact (cokernel.mapIso _ _ (constIsoLC B) (constIsoLC A) (constMap_phiLC f)).symm ≪≫
    (PreservesCokernel.iso C f).symm ≪≫ constIsoLC (cokernel f)

end WeilConjectures.TraceFormula.Finiteness


