-- Prove2me | Definitions.hex_00.hex_b1.Def_WeilConjectures_CurveTrace_PerfectGroupTraceSeparation
-- name    : WeilConjectures_CurveTrace_PerfectGroupTraceSeparation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:26.962563+00:00
-- url     : https://prove2.me/theorems/00b19667-e237-5d56-bf5e-d1c6a3e150b7
-- title:
--   The sum of the conjugates of an element of the group algebra of a finite group
-- statement:
--   Let $k$ be a commutative ring and $G$ a finite group.
--
--   The file contains one definition.
--
--   - `GroupWeightedTrace.centralSum`: for $a\in k[G]$, the element $\sum_{h\in G}h\,a\,h^{-1}$ of $k[G]$.
--
--   The file proves no property of it (for instance that it is central).
--
--   **Formalization Note.** $h$ denotes the basis element `MonoidAlgebra.single h 1`; finiteness of $G$ is a `Fintype` instance.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace WeilConjectures.CurveTrace.GroupWeightedTrace

variable (k G : Type*) [CommRing k] [Group G] [Fintype G]

def _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.centralSum (a : MonoidAlgebra k G) : MonoidAlgebra k G :=
  ∑ h : G, MonoidAlgebra.single h 1 * a * MonoidAlgebra.single h⁻¹ 1

end WeilConjectures.CurveTrace.GroupWeightedTrace

end


