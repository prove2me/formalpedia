-- Prove2me | Definitions.hex_73.hex_81.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameRightUnit
-- name    : WeilConjectures_CurveTrace_PerfectParallelIntegralFrameRightUnit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:12.809249+00:00
-- url     : https://prove2.me/theorems/7381d97f-5508-57f7-b272-704890c8da9c
-- title:
--   The balanced tensor product of a right module with the algebra itself is the module
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra and $M$ a right $A$-module (a module over $A^{\mathrm{op}}$), compatibly with $k$. The balanced tensor product $M\otimes_AA$ is `Balanced.Tensor k A M A`.
--
--   - `rightRegularBilinear`: the $k$-bilinear map $M\times A\to M$, $(m,a)\mapsto m\cdot a$.
--   - `rightRegularEval`: the induced $k$-linear map $M\otimes_AA\to M$.
--   - `rightRegularEquiv`: the $k$-linear isomorphism $M\otimes_AA\cong M$, with inverse $m\mapsto m\otimes1$.
--   - `rightWeightedOperator`: for an $A^{\mathrm{op}}$-linear endomorphism $f$ of $M$ and $a\in A$, the $k$-linear endomorphism $m\mapsto f(m)\cdot a$ of $M$.
--
--   **Formalization Note.** $m\cdot a$ is written `MulOpposite.op a • m`. The file states no relation between `rightWeightedOperator` and traces.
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
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

namespace WeilConjectures.CurveTrace.Balanced

variable (k A M : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]


def _root_.WeilConjectures.CurveTrace.Balanced.rightRegularBilinear : M →ₗ[k] A →ₗ[k] M :=
  (((Algebra.lsmul k k M : Aᵐᵒᵖ →ₐ[k] Module.End k M).toLinearMap).comp
    (MulOpposite.opLinearEquiv k (M := A)).toLinearMap).flip


def _root_.WeilConjectures.CurveTrace.Balanced.rightRegularEval : WeilConjectures.CurveTrace.Balanced.Tensor k A M A →ₗ[k] M :=
  WeilConjectures.CurveTrace.Balanced.lift (WeilConjectures.CurveTrace.Balanced.rightRegularBilinear k A M) (by
    intro a m b
    change MulOpposite.op b • (MulOpposite.op a • m) = MulOpposite.op (a * b) • m
    exact (mul_smul (MulOpposite.op b) (MulOpposite.op a) m).symm)


def _root_.WeilConjectures.CurveTrace.Balanced.rightRegularEquiv : WeilConjectures.CurveTrace.Balanced.Tensor k A M A ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap (WeilConjectures.CurveTrace.Balanced.rightRegularEval k A M) ((WeilConjectures.CurveTrace.Balanced.mk k A M A).flip (1 : A))
    (by
      ext m
      change MulOpposite.op (1 : A) • m = m
      simp only [MulOpposite.op_one, one_smul])
    (by
      apply WeilConjectures.CurveTrace.Balanced.hom_ext
      intro m a
      change WeilConjectures.CurveTrace.Balanced.mk k A M A (MulOpposite.op a • m) 1 = WeilConjectures.CurveTrace.Balanced.mk k A M A m a
      simpa only [smul_eq_mul, mul_one] using
        (WeilConjectures.CurveTrace.Balanced.mk_balance (k := k) (A := A) a m (1 : A)))


def _root_.WeilConjectures.CurveTrace.Balanced.rightWeightedOperator (f : M →ₗ[Aᵐᵒᵖ] M) (a : A) : M →ₗ[k] M :=
  (Algebra.lsmul k k M (MulOpposite.op a)).comp (f.restrictScalars k)

end WeilConjectures.CurveTrace.Balanced

end


