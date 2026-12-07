-- Prove2me | Definitions.hex_ba.hex_38.Def_WeilConjectures_Etale_CurvePic0FactsHeavy
-- name    : WeilConjectures_Etale_CurvePic0FactsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:35:48.069796+00:00
-- url     : https://prove2.me/theorems/ba384240-7a96-51cd-b22d-4c0a93e0f3a2
-- title:
--   The $\ell$-adic cohomology systems of a proper smooth curve over an algebraic closure of $\mathbb F_p$
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed of characteristic $p$, algebraic over $\mathbb F_p$ ($a^{p^n}=a$ for some $n>0$, for each $a$), and $c$ proper. For a prime $\ell$ invertible in $k$, `curveCohSystems` is a `CurveCohSystems ℓ X` whose genus is the genus of $K(X)$: $H^0$, $H^1$, $H^2$ with coefficients $\mathbb Z/\ell^{\nu+1}$ are free of ranks $1$, $2g$, $1$ compatibly with reduction, and higher cohomology vanishes. This heavy companion holds this construction.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ): cohomology of $\mu_n$ on a smooth projective curve over an algebraically closed field, p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots
import Definitions.hex_a0.hex_df.Def_WeilConjectures_Etale_CurveH1SystemHeavy
import Definitions.hex_71.hex_2f.Def_WeilConjectures_Etale_CurveSystemsHeavy1
import Definitions.hex_02.hex_f0.Def_WeilConjectures_Etale_CurveSystemsHeavy2
import Definitions.hex_bb.hex_2b.Def_WeilConjectures_Etale_CurvePic0Facts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The $\ell$-adic cohomology systems of a proper smooth curve over an algebraic closure of $\mathbb F_p$ -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The cohomology systems of a proper smooth curve: ranks `1`, `2g`, `1` and vanishing above degree `2`. -/
def curveCohSystems (halg : ∀ a : k, ∃ n : ℕ, 0 < n ∧ a ^ p ^ n = a) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) : CurveCohSystems ℓ X :=
  let hζ := WeilConjectures.Etale.exists_compatible_roots k hℓ
  { g := curveGenus c
    S0 := H0System c ℓ
    S1 := H1System c ℓ hℓ hζ.choose_spec.1 hζ.choose_spec.2 (pic0_divisible c p ℓ
      (Fact.out : ℓ.Prime).ne_zero) (pic0_card c p halg ℓ hℓ)
    S2 := H2System c ℓ hℓ hζ.choose_spec.1 hζ.choose_spec.2 (pic0_divisible c p)
    vanish := fun i hi ν ↦ subsingleton_Hfin c ℓ hℓ hζ.choose_spec.1 i hi ν }

end WeilConjectures.Etale


