-- Prove2me | Definitions.hex_b4.hex_8e.Def_WeilConjectures_CurveTrace_PerfectCoefficientBidual
-- name    : WeilConjectures_CurveTrace_PerfectCoefficientBidual
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:38.008288+00:00
-- url     : https://prove2.me/theorems/b48ebf18-0d55-5431-8a0f-c5ae6f1a0f31
-- title:
--   Double duality for a module given as the dual of another, with coefficients lifted to a higher universe
-- statement:
--   Let $k$ be a commutative ring, $M$ a finite projective $k$-module (so evaluation $M\to M^{\vee\vee}$ is an isomorphism) and $Q$ a $k$-module.
--   - `upTargetEquiv`: $\operatorname{Hom}_k(Q,k)\cong\operatorname{Hom}_k(Q,\mathrm{ULift}\,k)$.
--   - `coefficientBidualEquiv e`: for $e:Q\cong M^\vee$, the bijection $\mathrm{ULift}\,M\cong\operatorname{Hom}_k(Q,\mathrm{ULift}\,k)$ obtained from evaluation $M\cong M^{\vee\vee}$ and the dual of $e$; it sends $m$ to $q\mapsto e(q)(m)$.
-- source:
--   Auxiliary material of this formalization (linear algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Dual.Lemmas

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Double duality for a module given as the dual of another, with coefficients lifted to a higher universe -/

noncomputable section

namespace WeilConjectures.CurveTrace

variable (k : Type) [CommRing k] (M Q : Type) [AddCommGroup M] [AddCommGroup Q]
  [Module k M] [Module k Q] [Module.Finite k M] [Module.Projective k M]

/-- Linear forms with values in `k` or in `ULift k` correspond. -/
def upTargetEquiv : (Q →ₗ[k] k) ≃ (Q →ₗ[k] ULift.{1} k) where
  toFun f := ULift.moduleEquiv.symm.toLinearMap.comp f
  invFun f := ULift.moduleEquiv.toLinearMap.comp f
  left_inv f := by ext q; rfl
  right_inv f := by ext q; rfl

/-- `ULift M ≃ Hom_k(Q, ULift k)` for `Q ≃ M^∨`, through the double dual. -/
def coefficientBidualEquiv (e : Q ≃ₗ[k] Module.Dual k M) :
    ULift.{1} M ≃ (Q →ₗ[k] ULift.{1} k) :=
  (ULift.moduleEquiv : ULift.{1} M ≃ₗ[k] M).toEquiv.trans
    (((Module.evalEquiv k M).trans e.dualMap).toEquiv.trans (upTargetEquiv k Q))

theorem coefficientBidualEquiv_apply (e : Q ≃ₗ[k] Module.Dual k M) (m : ULift.{1} M) (q : Q) :
    coefficientBidualEquiv k M Q e m q = ULift.up (e q m.down) := rfl

end WeilConjectures.CurveTrace


