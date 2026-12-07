-- Prove2me | Definitions.hex_d7.hex_58.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffComparison
-- name    : WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:14.707394+00:00
-- url     : https://prove2.me/theorems/d758cacc-3b0f-555a-ba0e-899c0793443e
-- title:
--   The ring as a module over itself, in universe $1$
-- statement:
--   Let $R$ be a commutative ring in `Type`.
--
--   The file contains one abbreviation.
--
--   - `ProjectiveCoeff.Comparison.scalar`: the $R$-module $R$, taken in universe $1$ as the universe lift `ULift R`, as an object of the category of $R$-modules in universe $1$.
--
--   The file contains no comparison statement.
--
--   **Formalization Note.** The universe lift is needed because the module categories used with étale sheaves in this project are in universe $1$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.TensorProduct.Finite
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory TensorProduct

namespace WeilConjectures.CurveTrace.ProjectiveCoeff

namespace Comparison

variable {R : Type} [CommRing R]

abbrev _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Comparison.scalar : ModuleCat.{1} R := ModuleCat.of R (ULift.{1} R)

end Comparison

end WeilConjectures.CurveTrace.ProjectiveCoeff

end


