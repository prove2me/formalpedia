-- Prove2me | Definitions.hex_52.hex_db.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameScalarComplex
-- name    : WeilConjectures_CurveTrace_PerfectParallelIntegralFrameScalarComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:35.455056+00:00
-- url     : https://prove2.me/theorems/52db4501-a052-54c7-870a-1025901ca2d4
-- title:
--   A complex of right modules over an algebra as a complex over the base ring, with endomorphisms weighted by right multiplication
-- statement:
--   Let $k$ be a commutative ring and $A$ a $k$-algebra; right $A$-modules are modules over $A^{\mathrm{op}}$.
--
--   - `IntegralFrameTrace.rightScalarFunctor`: restriction of scalars from right $A$-modules to $k$-modules (an abbreviation).
--   - `IntegralFrameTrace.rightScalarAction`: for $a\in A$, the natural endomorphism of this functor given by right multiplication by $a$.
--   - `IntegralFrameTrace.rightScalarComplex`: the functor applied degreewise to a complex $C$ of right $A$-modules (an abbreviation).
--   - `IntegralFrameTrace.rightScalarWeightedMap`: for an endomorphism $\varphi$ of $C$ and $a\in A$, the endomorphism of the $k$-complex given by $\varphi$ followed by right multiplication by $a$.
--   - `IntegralFrameTrace.rightScalarComplex_finite`, `rightScalarComplex_projective`: if the terms of $C$ are finite projective right $A$-modules and $A$ is finite projective over $k$, the terms of the $k$-complex are finite and projective. Registered as instances.
--
--   **Formalization Note.** $k$, $A$ are in `Type`, modules in universe $1$. Two local instances give a right $A$-module its $k$-module structure. The file also declares the local instances `scalarComplexModule`, `scalarComplexTower`, not named above.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_87.hex_b2.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameRegularTrace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

variable (k A : Type) [CommRing k] [Ring A] [Algebra k A]

local instance _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.scalarComplexModule (M : ModuleCat.{1} Aᵐᵒᵖ) : Module k M :=
  Module.compHom M (algebraMap k Aᵐᵒᵖ)

local instance _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.scalarComplexTower (M : ModuleCat.{1} Aᵐᵒᵖ) : IsScalarTower k Aᵐᵒᵖ M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl


abbrev _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarFunctor : ModuleCat.{1} Aᵐᵒᵖ ⥤ ModuleCat.{1} k :=
  ModuleCat.restrictScalars (algebraMap k Aᵐᵒᵖ)


def _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarAction (a : A) : WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarFunctor k A ⟶ WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarFunctor k A where
  app M := ModuleCat.ofHom (Algebra.lsmul k k M (MulOpposite.op a))
  naturality M N f := by
    ext x
    change MulOpposite.op a • f.hom x = f.hom (MulOpposite.op a • x)
    exact (f.hom.map_smul (MulOpposite.op a) x).symm


abbrev _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarComplex (C : CochainComplex (ModuleCat.{1} Aᵐᵒᵖ) ℤ) :
    CochainComplex (ModuleCat.{1} k) ℤ :=
  ((WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarFunctor k A).mapHomologicalComplex (.up ℤ)).obj C


def _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarWeightedMap {C : CochainComplex (ModuleCat.{1} Aᵐᵒᵖ) ℤ}
    (φ : End C) (a : A) : End (WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarComplex k A C) :=
  ((WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarFunctor k A).mapHomologicalComplex (.up ℤ)).map φ ≫
    (NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarAction k A a) (.up ℤ)).app C

variable (C : CochainComplex (ModuleCat.{1} Aᵐᵒᵖ) ℤ)
  [∀ q, Module.Finite Aᵐᵒᵖ (C.X q)] [∀ q, Module.Projective Aᵐᵒᵖ (C.X q)]
  [Module.Finite k A] [Module.Projective k A]

instance _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarComplex_finite (q : ℤ) :
    Module.Finite k ((WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarComplex k A C).X q) :=
  WeilConjectures.CurveTrace.Balanced.rightRegular_moduleFinite k A (C.X q)

instance _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarComplex_projective (q : ℤ) :
    Module.Projective k ((WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarComplex k A C).X q) :=
  WeilConjectures.CurveTrace.Balanced.rightRegular_moduleProjective k A (C.X q)

end WeilConjectures.CurveTrace.IntegralFrameTrace

end


