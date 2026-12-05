-- Prove2me | Definitions.hex_bb.hex_2b.Def_WeilConjectures_Etale_CurvePic0Facts
-- name    : WeilConjectures_Etale_CurvePic0Facts
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:31:52.681079+00:00
-- url     : https://prove2.me/theorems/bb2b5c1d-de90-5c48-bb01-963c69cca9ea
-- title:
--   Divisibility and torsion of $\operatorname{Pic}^0$ of a curve, and the shape of its $\ell$-adic cohomology
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed of characteristic $p$ prime and $c$ proper.
--   - `pic0_divisible`: $\operatorname{Pic}^0$ of $K(X)/k$ is divisible: for $n\ne 0$, every class is an $n$-th multiple.
--   - `curveGenus c`: the genus of $K(X)/k$.
--   - `pic0_card`: if every element of $k$ satisfies $a^{p^n}=a$ for some $n>0$ (i.e. $k$ is algebraic over $\mathbb F_p$) and $\ell$ is a prime invertible in $k$, then $\#\operatorname{Pic}^0[\ell^{\nu+1}]=\ell^{2g(\nu+1)}$ for all $\nu$.
--   - `CurveCohSystems ℓ Y`: a structure recording, for a scheme $Y$, a natural number $g$, free systems (compatible isomorphisms $H^i(Y_{ét},\mathbb Z/\ell^{\nu+1})\cong(\mathbb Z/\ell^{\nu+1})^r$) of ranks $1$, $2g$, $1$ in degrees $0,1,2$, and the vanishing of $H^i(Y_{ét},\mathbb Z/\ell^{\nu+1})$ for $i\ge 3$.
--
--   **Formalization Note.** `pic0_card` uses the algebraicity of $k$ over $\mathbb F_p$ as an explicit hypothesis.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_85.hex_87.Def_WeilConjectures_Etale_CompatRoots
import Definitions.hex_67.hex_19.Def_WeilConjectures_Etale_CurveSystems
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_27.hex_22.Thm_AlgebraicCurve_Pic0_natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Divisibility and torsion of $\operatorname{Pic}^0$ of a curve, and the shape of its $\ell$-adic cohomology -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (p : ℕ) [Fact p.Prime] [CharP k p]

include p in

theorem pic0_divisible :
    letI := ffAlg c
    ∀ n : ℕ, n ≠ 0 → ∀ x : Pic0 k X.functionField, ∃ y, n • y = x := by
  letI := ffAlg c
  haveI := WeilConjectures.isCurveOver_functionField c
  exact fun n hn x ↦ Pic0.exists_nsmul_eq_of_charP k X.functionField p
    (exists_transcendental_finiteDimensional c) n hn x

/-- The genus of the function field of the curve. -/
abbrev curveGenus : ℕ :=
  letI := ffAlg c
  genusFF k X.functionField

theorem pic0_card (halg : ∀ a : k, ∃ n : ℕ, 0 < n ∧ a ^ p ^ n = a) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) :
    letI := ffAlg c
    ∀ ν, Nat.card (tors (Pic0 k X.functionField) (ℓ ^ (ν + 1))) =
      ℓ ^ (2 * curveGenus c * (ν + 1)) := by
  letI := ffAlg c
  haveI := WeilConjectures.isCurveOver_functionField c
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  haveI := AlgebraicCurve.essFiniteType_functionField c
  intro ν
  rw [Curve.tors_eq_torsion]
  exact Pic0.natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self k X.functionField
    p halg ℓ hℓ (ν + 1)

/-- Free systems of ranks `1`, `2g`, `1` for the `ℤ/ℓ^(ν+1)`-cohomology of `Y` in degrees `0`, `1`, `2`, with vanishing in degrees at least `3`. -/
structure CurveCohSystems (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{0}) where

  g : ℕ
  S0 : FreeSystem ℓ Y 0 1
  S1 : FreeSystem ℓ Y 1 (2 * g)
  S2 : FreeSystem ℓ Y 2 1
  vanish : ∀ i, 3 ≤ i → ∀ ν, Subsingleton (Hfin ℓ Y ν i)

end WeilConjectures.Etale


