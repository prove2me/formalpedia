-- Prove2me | Definitions.hex_71.hex_2f.Def_WeilConjectures_Etale_CurveSystemsHeavy1
-- name    : WeilConjectures_Etale_CurveSystemsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:32:28.284842+00:00
-- url     : https://prove2.me/theorems/712f77a0-8355-5b5c-a4f8-ce4e335cd002
-- title:
--   Vanishing of $H^i(X,\mathbb Z/\ell^{\nu+1})$ for $i\ge 3$ on a proper smooth curve
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper. For a prime $\ell$ invertible in $k$ and a primitive $\ell^{\nu+1}$-th root of unity for each $\nu$, $H^i(X_{ét},\mathbb Z/\ell^{\nu+1})=0$ for all $i\ge 3$ and all $\nu$ (`subsingleton_Hfin`). This heavy companion holds this vanishing.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.11 (tag 03RT): torsion cohomology of a finite type scheme of dimension 1 over an algebraically closed field vanishes in degrees ≥ 3, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_13.Def_WeilConjectures_Etale_CurveCohomologyHeavy1
import Definitions.hex_67.hex_19.Def_WeilConjectures_Etale_CurveSystems

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of $H^i(X,\mathbb Z/\ell^{\nu+1})$ for $i\ge 3$ on a proper smooth curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {ζ : ℕ → k} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)

include c hℓ hζ in

theorem subsingleton_Hfin (i : ℕ) (hi : 3 ≤ i) (ν : ℕ) : Subsingleton (Hfin ℓ X ν i) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
  have := subsingleton_H_mu c (ℓ ^ (ν + 1)) (natCast_pow_ne_zero ℓ hℓ _) m
  exact (hIso (zetaIso c ℓ hζ ν) (m + 3)).toEquiv.subsingleton

variable (hdivAll : letI := ffAlg c;
  ∀ n : ℕ, n ≠ 0 → ∀ x : AlgebraicCurve.Pic0 k X.functionField, ∃ y, n • y = x)

end WeilConjectures.Etale


