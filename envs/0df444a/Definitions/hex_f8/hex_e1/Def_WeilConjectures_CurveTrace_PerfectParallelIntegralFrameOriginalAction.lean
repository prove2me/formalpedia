-- Prove2me | Definitions.hex_f8.hex_e1.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameOriginalAction
-- name    : WeilConjectures_CurveTrace_PerfectParallelIntegralFrameOriginalAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:31:05.183249+00:00
-- url     : https://prove2.me/theorems/f8e1e47f-2bce-5b1f-b5a8-9bfe95841711
-- title:
--   On a complex of modules over a group algebra $k[G]$, an endomorphism weighted by right multiplication by $g^{-1}$ through the antipode equals multiplication by $g$ followed by the endomorphism
-- statement:
--   Let $k$ be a commutative ring, $G$ a group, $C$ a complex (indexed by $\mathbb Z$) of $k[G]$-modules, $\varphi$ an endomorphism of $C$ and $g\in G$. The functor `GroupRingOpposite.rightFunctor` turns a left $k[G]$-module into a right one through the antipode $h\mapsto h^{-1}$; for an endomorphism $\psi$ of a complex of right $k[G]$-modules and $a\in k[G]$, `IntegralFrameTrace.rightScalarWeightedMap` is the endomorphism of the underlying complex of $k$-modules given by $\psi$ followed by right multiplication by $a$; `GroupScalarChange.complexGroupAction` is multiplication by $g$ on the underlying complex of abelian groups.
--
--   The file contains one theorem.
--
--   - `IntegralFrameTrace.originalComplex_weighted_map`: the map of complexes of abelian groups underlying the weighted map of $\varphi$ (viewed on right modules) with weight $g^{-1}$ equals multiplication by $g$ followed by the map underlying $\varphi$.
--
--   **Formalization Note.** $k$ and $G$ are in `Type`, modules in universe $1$. The weight is the element `MonoidAlgebra.single g⁻¹ 1` of $k[G]$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
import Definitions.hex_32.hex_a9.Def_WeilConjectures_CurveTrace_PerfectLiftComplexGroupAction
import Definitions.hex_52.hex_db.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameScalarComplex
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

variable (k G : Type) [CommRing k] [Group G]
  (C : CochainComplex (ModuleCat.{1} (MonoidAlgebra k G)) ℤ)


theorem _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplex_weighted_map (φ : End C) (g : G) :
    ((forget₂ (ModuleCat.{1} k) Ab.{1}).mapHomologicalComplex (.up ℤ)).map
      (WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarWeightedMap k (MonoidAlgebra k G)
        (((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).mapHomologicalComplex (.up ℤ)).map φ)
        (MonoidAlgebra.single g⁻¹ 1)) =
    WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction k G C g ≫
      ((forget₂ (ModuleCat.{1} (MonoidAlgebra k G)) Ab.{1}).mapHomologicalComplex (.up ℤ)).map φ := by
  ext q x
  change C.X q at x
  change (WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G)
      (MulOpposite.op (MonoidAlgebra.single g⁻¹ 1)) • (φ.f q).hom x =
    (φ.f q).hom ((MonoidAlgebra.single g 1 : MonoidAlgebra k G) • x)
  rw [WeilConjectures.CurveTrace.GroupRingOpposite.antipode_single, inv_inv]
  exact ((φ.f q).hom.map_smul (MonoidAlgebra.single g 1) x).symm

end WeilConjectures.CurveTrace.IntegralFrameTrace

end


