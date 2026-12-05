-- Prove2me | Definitions.hex_43.hex_29.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy1
-- name    : WeilConjectures_Etale_AffineLineChartLerayIsoHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:26:16.828274+00:00
-- url     : https://prove2.me/theorems/4329ca6a-151a-5029-894f-e5f1a7b03d85
-- title:
--   The trace isomorphism $R^2\pi_!(\mathbb Z/\ell^{\nu+1})\cong\mathbb Z/\ell^{\nu+1}$ of the affine line
-- statement:
--   Let $\ell$ be a prime, $K$ a perfect field with $\ell\neq 0$ in $K$, $A$ a finitely generated $K$-algebra and $\pi:\mathbb A^1_A\to\operatorname{Spec}A$, compactified by $\mathbb P^1_A$. Write $R^qf_!=R^qp_*\circ j_!$ for a morphism $f=p\circ j$ with $j$ an open immersion and $p$ proper (`RfShriek.higher j p q`).
--
--   Given $\nu$ and $\zeta\in A$ with $\zeta^{\ell^{\nu+1}}=1$ and $\zeta^k-1$ a unit for $0<k<\ell^{\nu+1}$, `affineLineTraceLevel` is an isomorphism $$R^2\pi_!\big(\mathbb Z/\ell^{\nu+1}\big)\cong\mathbb Z/\ell^{\nu+1}$$ of étale sheaves on $\operatorname{Spec}A$ (constant coefficients), obtained from the relative trace isomorphism of the affine line determined by $\zeta$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, the trace map for the affine line $\mathbb A^1_S$ defined through $\mathbb P^1_S$, and its composition with the trace of a quasi-finite map, pp. 140–141 (PDF pp. 156–157). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, Théorème 2.9 (the trace morphism $\mathrm{Tr}_f$ and its compatibility with composition), PDF p. 364. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry
import Definitions.hex_d1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineRelativeTraceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace isomorphism $R^2\pi_!(\mathbb Z/\ell^{\nu+1})\cong\mathbb Z/\ell^{\nu+1}$ of the affine line -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine

open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace isomorphism `R²π_!(ℤ/ℓ^(ν+1)) ≅ ℤ/ℓ^(ν+1)` for the affine line over `Spec A`, determined by `ζ`. -/
def affineLineTraceLevel (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (ν : ℕ) {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1)) :
    (RfShriek.higher (P1.ιU A) (P1.π A) 2).obj
        (constZN (Spec (.of (Polynomial A))) (ℓ ^ (ν + 1))) ≅
      constZN (Spec (.of A)) (ℓ ^ (ν + 1)) :=
  affineLineRelativeTraceIso K (ℓ ^ (ν + 1)) hζ hu
    (isUnit_natCast (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) _
      (natCast_pow_ne_zero ℓ hℓ (ν + 1)))
    (by simpa only [map_natCast] using
      (isUnit_iff_ne_zero.2 (natCast_pow_ne_zero ℓ hℓ (ν + 1))).map (algebraMap K A))

end WeilConjectures.Etale


