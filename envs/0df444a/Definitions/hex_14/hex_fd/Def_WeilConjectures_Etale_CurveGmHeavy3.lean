-- Prove2me | Definitions.hex_14.hex_fd.Def_WeilConjectures_Etale_CurveGmHeavy3
-- name    : WeilConjectures_Etale_CurveGmHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:13.165733+00:00
-- url     : https://prove2.me/theorems/14fd578c-685d-54be-ba92-c9ec89725353
-- title:
--   $H^1(X,\mathbb G_m)$ of a smooth curve as divisors modulo principal divisors
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed, $X$ quasi-compact, and an algebra structure making $K(X)$ finite-dimensional over $k(T)$. `H1Gm_equiv` is an additive isomorphism
--   $$\mathcal D(X)/\operatorname{div}\big((j_*\mathbb G_{m,\eta})(X)\big)\;\cong\;H^1(X_{ét},\mathbb G_m),$$
--   obtained from the long exact sequence of the divisor sequence and the vanishing of $H^1$ of $j_*\mathbb G_{m,\eta}$. This heavy companion holds this isomorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_06.hex_d0.Def_WeilConjectures_Etale_CurveGmHeavy2
import Definitions.hex_70.hex_91.Def_WeilConjectures_Etale_GenericLerayHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^1(X,\mathbb G_m)$ of a smooth curve as divisors modulo principal divisors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

variable [CompactSpace X] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

/-- Global divisors modulo the divisors of global sections of `j_* 𝔾_{m,η}` are isomorphic to `H^1(X, 𝔾_m)`. -/
def H1Gm_equiv :
    (ToType ((Dq c).obj.obj (op (termObj X))) ⧸
      ((divMap c).hom.app (op (termObj X))).hom.range) ≃+ (Gm X).H 1 :=
  H1Equiv (divSeq_shortExact c) (termIsTerminal X) (H_pushforward_Gm_subsingleton c 0)

end WeilConjectures.Etale


