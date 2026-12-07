-- Prove2me | Definitions.hex_20.hex_3d.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameAntipode
-- name    : WeilConjectures_CurveTrace_PerfectParallelIntegralFrameAntipode
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:07.278581+00:00
-- url     : https://prove2.me/theorems/203d2ae6-0546-510e-ab96-d279909da473
-- title:
--   Local instances: the group algebra of a finite group is a finite free module over its coefficient ring
-- statement:
--   Let $k$ be a commutative ring and $G$ a finite group.
--
--   The file contains two local instances and nothing else.
--
--   - `antipodeRegularFree`: the group algebra $k[G]$ is a free $k$-module, with basis the elements of $G$.
--   - `antipodeRegularFinite`: the group algebra $k[G]$ is a finite $k$-module.
--
--   The file contains no statement about the antipode $g\mapsto g^{-1}$.
--
--   **Formalization Note.** Both instances are `local`: they are not active in files importing this one unless reactivated. $k$ and $G$ are in `Type`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.Ring.Equiv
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
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open scoped BigOperators

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

variable (k G : Type) [CommRing k] [Group G] [Fintype G]

local instance _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.antipodeRegularFree : Module.Free k (MonoidAlgebra k G) :=
  Module.Free.of_basis (MonoidAlgebra.basis G k)

local instance _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.antipodeRegularFinite : Module.Finite k (MonoidAlgebra k G) :=
  Module.Finite.of_basis (MonoidAlgebra.basis G k)

end WeilConjectures.CurveTrace.IntegralFrameTrace

end


