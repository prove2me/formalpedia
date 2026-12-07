-- Prove2me | Definitions.hex_95.hex_52.Def_WeilConjectures_Etale_GeomCurveSystemsHeavy
-- name    : WeilConjectures_Etale_GeomCurveSystemsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T17:59:43.495693+00:00
-- url     : https://prove2.me/theorems/95528fce-c0fe-5047-91ea-2f3f34e11799
-- title:
--   The $\ell$-adic cohomology systems of a curve over a finite field after base change to $\bar k$
-- statement:
--   Let $k$ be a finite field of characteristic $p$, $f:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, proper and geometrically integral, and $\bar X=X\times_k\bar k$ its base change to an algebraic closure $\bar k$. For a prime $\ell\ne p$, `geomCohSystems` is the structure `CurveCohSystems ℓ X̄`: the groups $H^i(\bar X_{ét},\mathbb Z/\ell^{\nu+1})$ are free of ranks $1$, $2g$, $1$ for $i=0,1,2$, for some natural number $g$ (systems of free $\mathbb Z/\ell^{\nu+1}$-modules), and vanish for $i\ge 3$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ba.hex_38.Def_WeilConjectures_Etale_CurvePic0FactsHeavy
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The $\ell$-adic cohomology systems of a curve over a finite field after base change to $\bar k$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f]
  [GeometricallyIntegral f]

/-- The cohomology systems of the base change to an algebraic closure of a curve over a finite field. -/
def geomCohSystems (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) : CurveCohSystems ℓ (geom f) :=
  have : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  curveCohSystems (geomToSpec f) p (algebraicClosure_pow_eq_self p) ℓ
    (natCast_ne_zero_algebraicClosure p hℓp)

end WeilConjectures.Etale


