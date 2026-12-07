-- Prove2me | Definitions.hex_4d.hex_b8.Def_WeilConjectures_CurveTrace_TraceCurveCancellation
-- name    : WeilConjectures_CurveTrace_TraceCurveCancellation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:30.290287+00:00
-- url     : https://prove2.me/theorems/4db8c6ac-6a4b-52bb-91e5-a751b1cee673
-- title:
--   The level $n\cdot d'$, where $d'$ is the prime-to-$p$ part of $d$
-- statement:
--   The file contains one abbreviation.
--
--   - `Trace.Curve.raisedLevel p d n`: for natural numbers $p$, $d$, $n$, the natural number $n\cdot d'$, where $d'$ is the quotient of $d$ by the largest power of $p$ dividing it.
--
--   The file contains no cancellation statement.
--
--   **Formalization Note.** $d'$ is Mathlib's `ordCompl[p] d`; $p$ is not assumed prime in the definition.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.DirectSum.Finite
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

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


abbrev _root_.WeilConjectures.CurveTrace.Trace.Curve.raisedLevel (p d n : ℕ) : ℕ := n * ordCompl[p] d

end WeilConjectures.CurveTrace.Trace.Curve

end


