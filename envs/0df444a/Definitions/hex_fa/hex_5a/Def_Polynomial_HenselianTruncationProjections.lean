-- Prove2me | Definitions.hex_fa.hex_5a.Def_Polynomial_HenselianTruncationProjections
-- name    : Polynomial_HenselianTruncationProjections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:56:56.538023+00:00
-- url     : https://prove2.me/theorems/fa5aa6b7-29c4-55ce-b63b-f837fe1c3e15
-- title:
--   Transition maps between truncations of $R[X]$ and of $R\{X\}$
-- statement:
--   For $m\le n$: `truncationProjection R h` is the projection $R[X]/(X^{n+1})\to R[X]/(X^{m+1})$, and, for $R$ local, `henselianTruncationProjection R h` is the projection $R\{X\}/(X^{n+1})\to R\{X\}/(X^{m+1})$, where $R\{X\}$ is the henselization of $R[X]$ at $(\mathfrak m_R,X)$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §7, proof of the key lemma 7.7, reduction to the case $B=A\{t\}$ (the henselization of $A[t]$ at $(\mathfrak m_A,t)$) and the truncations $A\{t\}/t^{\nu+1}A\{t\}$, pp. 76–79 (PDF pp. 92–95). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transition maps between truncations of $R[X]$ and of $R\{X\}$ -/

set_option autoImplicit false

noncomputable section
universe u
namespace Polynomial

/-- The projection `R[X] ⧸ (X ^ (n + 1)) → R[X] ⧸ (X ^ (m + 1))` for `m ≤ n`. -/
def truncationProjection (R : Type u) [CommRing R]
    {m n : ℕ} (h : m ≤ n) : truncationRing R n →+* truncationRing R m :=
  Ideal.Quotient.factor (by
    change Ideal.span {(X : R[X]) ^ (n + 1)} ≤ Ideal.span {(X : R[X]) ^ (m + 1)}
    exact Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (X : R[X]) (Nat.add_le_add_right h 1)))

/-- The projection between the truncations of `henselianOrigin R` at `X ^ (n + 1)` and `X ^ (m + 1)`, for `m ≤ n`. -/
def henselianTruncationProjection (R : Type u) [CommRing R] [IsLocalRing R]
    {m n : ℕ} (h : m ≤ n) :
    henselianTruncationRing R n →+* henselianTruncationRing R m :=
  Ideal.Quotient.factor (Ideal.map_mono (f := algebraMap R[X] (henselianOrigin R)) (by
    change Ideal.span {(X : R[X]) ^ (n + 1)} ≤ Ideal.span {(X : R[X]) ^ (m + 1)}
    exact Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (X : R[X]) (Nat.add_le_add_right h 1))))

end Polynomial


