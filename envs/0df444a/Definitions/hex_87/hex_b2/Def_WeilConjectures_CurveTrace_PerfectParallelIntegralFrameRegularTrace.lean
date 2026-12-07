-- Prove2me | Definitions.hex_87.hex_b2.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameRegularTrace
-- name    : WeilConjectures_CurveTrace_PerfectParallelIntegralFrameRegularTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:07:59.498331+00:00
-- url     : https://prove2.me/theorems/87b2f2dd-8588-5479-b991-67570af18293
-- title:
--   A finite projective right module over an algebra that is finite projective over the base ring is finite projective over the base ring
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra that is finite and projective as a $k$-module, and $M$ a right $A$-module (a module over $A^{\mathrm{op}}$, compatibly with $k$) that is finite and projective over $A^{\mathrm{op}}$.
--
--   - `Balanced.rightRegular_moduleFinite`: $M$ is a finite $k$-module.
--   - `Balanced.rightRegular_moduleProjective`: $M$ is a projective $k$-module.
--
--   The file contains no trace statement.
--
--   **Formalization Note.** The rings and modules are in arbitrary universes.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
import Definitions.hex_87.hex_aa.Def_WeilConjectures_CurveTrace_PerfectBalancedProjective
import Definitions.hex_73.hex_81.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameRightUnit
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

namespace WeilConjectures.CurveTrace.Balanced

variable (k A M : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]
  [Module.Finite k A] [Module.Projective k A]

include A in

theorem _root_.WeilConjectures.CurveTrace.Balanced.rightRegular_moduleFinite : Module.Finite k M := by
  letI : Module.Finite k (WeilConjectures.CurveTrace.Balanced.Tensor k A M A) :=
    WeilConjectures.CurveTrace.Balanced.finite_tensor (k := k) (A := A) (M := M) (N := A)
  exact Module.Finite.equiv (WeilConjectures.CurveTrace.Balanced.rightRegularEquiv k A M)

include A in

theorem _root_.WeilConjectures.CurveTrace.Balanced.rightRegular_moduleProjective : Module.Projective k M := by
  letI : Module.Projective k (WeilConjectures.CurveTrace.Balanced.Tensor k A M A) :=
    WeilConjectures.CurveTrace.Balanced.projective_tensor (k := k) (A := A) (M := M) (N := A)
  exact Module.Projective.of_equiv (WeilConjectures.CurveTrace.Balanced.rightRegularEquiv k A M)

end WeilConjectures.CurveTrace.Balanced

end


