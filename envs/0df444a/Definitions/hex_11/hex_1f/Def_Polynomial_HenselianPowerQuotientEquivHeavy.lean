-- Prove2me | Definitions.hex_11.hex_1f.Def_Polynomial_HenselianPowerQuotientEquivHeavy
-- name    : Polynomial_HenselianPowerQuotientEquivHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:01.653752+00:00
-- url     : https://prove2.me/theorems/111f78b1-f066-5a58-abbb-50ce9488f10e
-- title:
--   $R\langle t\rangle/(t^n)\cong R[t]/(t^n)$
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For a henselian local ring $R$, `henselianPowerQuotientEquiv R n` is an $R$-algebra isomorphism $R\langle t\rangle/(t^n)\cong R[t]/(t^n)$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fa.hex_5a.Def_Polynomial_HenselianTruncationProjections
import Definitions.hex_dc.hex_9b.Def_Polynomial_PolynomialPowerQuotients
import Definitions.hex_9a.hex_ee.Def_Polynomial_HenselianTruncationComparisonHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $R\langle t\rangle/(t^n)\cong R[t]/(t^n)$ -/

set_option autoImplicit false

noncomputable section
universe u
namespace Polynomial

/-- The `R`-algebra isomorphism `R⟨t⟩ ⧸ (t^n) ≃ R[t] ⧸ (t^n)` for `R` henselian local. -/
noncomputable def henselianPowerQuotientEquiv
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) :
    henselianPowerQuotient R n ≃ₐ[R] polynomialPowerQuotient R n := by
  cases n with
  | zero =>
      letI polynomialZeroUnique : Unique (polynomialPowerQuotient R 0) :=
        ⟨⟨0⟩, fun z ↦ Subsingleton.elim z 0⟩
      letI henselianZeroUnique : Unique (henselianPowerQuotient R 0) :=
        ⟨⟨0⟩, fun z ↦ Subsingleton.elim z 0⟩
      exact { RingEquiv.ofUnique with commutes' := fun _ ↦ Subsingleton.elim _ _ }
  | succ n => exact henselianTruncationEquiv R n

end Polynomial


