-- Prove2me | Definitions.hex_dc.hex_61.Def_Polynomial_HenselianOriginResidueEquiv
-- name    : Polynomial_HenselianOriginResidueEquiv
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:56:53.718434+00:00
-- url     : https://prove2.me/theorems/dc6187e8-d3c1-532b-bb14-79d141e5216b
-- title:
--   The residue field of $R[t]$ at $(\mathfrak m,t)$
-- statement:
--   For a local ring $R$, the private declaration `originPolynomialResidueEquiv R` is the ring isomorphism $R[t]/(\mathfrak m_R,t)\cong\kappa(R)$ induced by $p\mapsto p(0)\bmod\mathfrak m_R$.
--
--   **Formalization Note.** The only declaration of the file is private.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The residue field of $R[t]$ at $(\mathfrak m,t)$ -/

set_option autoImplicit false

noncomputable section
universe u

open IsLocalRing
open WeilConjectures.Etale.Henselization

namespace Polynomial

/-- The ring isomorphism `R[X] ⧸ (𝔪, X) ≃ ResidueField R`. -/
private def originPolynomialResidueEquiv
    (R : Type u) [CommRing R] [IsLocalRing R] :
    (R[X] ⧸ originPolynomialIdeal R) ≃+* ResidueField R := by
  let ρ : R[X] →+* ResidueField R := (residue R).comp (constantCoeff (R := R))
  have hρ : Function.Surjective ρ :=
    (residue_surjective (R := R)).comp (constantCoeff_surjective (R := R))
  have hk : RingHom.ker ρ = originPolynomialIdeal R := by
    apply Ideal.ext
    intro p
    change residue R (constantCoeff p) = 0 ↔ constantCoeff p ∈ maximalIdeal R
    exact residue_eq_zero_iff _
  exact (Ideal.quotEquivOfEq hk.symm).trans (ρ.quotientKerEquivOfSurjective hρ)

end Polynomial


