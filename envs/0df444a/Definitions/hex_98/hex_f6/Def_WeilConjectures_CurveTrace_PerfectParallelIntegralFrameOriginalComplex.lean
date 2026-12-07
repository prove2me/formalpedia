-- Prove2me | Definitions.hex_98.hex_f6.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameOriginalComplex
-- name    : WeilConjectures_CurveTrace_PerfectParallelIntegralFrameOriginalComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:14.628536+00:00
-- url     : https://prove2.me/theorems/98f62531-7892-5376-895a-4dbdcb64d608
-- title:
--   Local instances: a complex of finite projective modules over a group algebra, viewed as right modules, has finite projective terms
-- statement:
--   Let $k$ be a commutative ring, $G$ a finite group and $C$ a cochain complex of $k[G]$-modules indexed by $\mathbb Z$ whose terms are finite sets and projective $k[G]$-modules. Restriction of scalars along the antipode $g\mapsto g^{-1}$ turns a left $k[G]$-module into a module over the opposite ring $k[G]^{\mathrm{op}}$ (`GroupRingOpposite.rightFunctor`); applying it degreewise gives a complex $C^{\mathrm r}$ of $k[G]^{\mathrm{op}}$-modules.
--
--   The file contains two local instances and nothing else.
--
--   - `originalComplexRightFinite`: every term of $C^{\mathrm r}$ is a finite $k[G]^{\mathrm{op}}$-module.
--   - `originalComplexRightProjective`: every term of $C^{\mathrm r}$ is a projective $k[G]^{\mathrm{op}}$-module.
--
--   **Formalization Note.** Both instances are `local`. $k$ and $G$ are in `Type`, modules in universe $1$; the finiteness hypothesis on the terms of $C$ is finiteness of the underlying sets.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

variable (k G : Type) [CommRing k] [Group G] [Fintype G]
  (C : CochainComplex (ModuleCat.{1} (MonoidAlgebra k G)) ℤ)
  [∀ q, Finite (C.X q)] [∀ q, Module.Projective (MonoidAlgebra k G) (C.X q)]

local instance _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite (q : ℤ) :
    Module.Finite (MonoidAlgebra k G)ᵐᵒᵖ
      ((((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).mapHomologicalComplex (.up ℤ)).obj C).X q) := by
  change Module.Finite (MonoidAlgebra k G)ᵐᵒᵖ
    ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj (C.X q))
  haveI : Finite ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).obj (C.X q)) :=
    WeilConjectures.CurveTrace.GroupRingOpposite.finite_right k G (C.X q)
  exact Module.Finite.of_finite

local instance _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective (q : ℤ) :
    Module.Projective (MonoidAlgebra k G)ᵐᵒᵖ
      ((((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor k G).mapHomologicalComplex (.up ℤ)).obj C).X q) :=
  WeilConjectures.CurveTrace.GroupRingOpposite.projective_right k G (C.X q)

end WeilConjectures.CurveTrace.IntegralFrameTrace

end


