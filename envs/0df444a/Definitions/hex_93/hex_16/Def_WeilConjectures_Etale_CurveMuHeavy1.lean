-- Prove2me | Definitions.hex_93.hex_16.Def_WeilConjectures_Etale_CurveMuHeavy1
-- name    : WeilConjectures_Etale_CurveMuHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:11:04.917143+00:00
-- url     : https://prove2.me/theorems/931651c6-62fe-5a58-8814-39018fe1e82c
-- title:
--   $H^2(X,\mu_n)$ of a smooth curve as $H^1(X,\mathbb G_m)/n$, and vanishing in degree at least three
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper; $n\ne 0$ invertible in $k$, $X$ quasi-compact, $K(X)$ finite over $k(T)$.
--   - `cokerMu` and `H2mu_equiv`: additive isomorphisms $H^1(X_{ét},\mathbb G_m)/nH^1(X_{ét},\mathbb G_m)\cong H^2(X_{ét},\mu_n)$, from the Kummer sequence and $H^2(\mathbb G_m)=0$.
--   - $H^{m+3}(X_{ét},\mu_n)=0$ for all $m\ge 0$ (`H_mu_subsingleton`, without properness).
--
--   This heavy companion holds these statements, which the bundle on $H^1(\mu_n)$ leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 28 (Kummer theory), p. 30. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_69.hex_b7.Thm_WeilConjectures_Etale_H_Gm_subsingleton_of_two_le
import Definitions.hex_74.hex_9a.Def_WeilConjectures_Etale_CurveMu

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^2(X,\mu_n)$ of a smooth curve as $H^1(X,\mathbb G_m)/n$, and vanishing in degree at least three -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

variable (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

variable [CompactSpace X] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

/-- The cokernel of multiplication by `n` on `H^1(X, 𝔾_m)` is isomorphic to `H^2(X, μ_n)`. -/
def cokerMu : ((Gm X).H 1 ⧸ (Sheaf.H.map (n • 𝟙 (Gm X)) 1).range) ≃+ (mu X n).H 2 :=
  cokerEquiv (Kummer.shortExact n (isUnit_natCast c n hn)) 1 (WeilConjectures.Etale.H_Gm_subsingleton_of_two_le c 0)

/-- `H^1(X, 𝔾_m)` modulo `n` times itself is isomorphic to `H^2(X, μ_n)`. -/
def H2mu_equiv : ((Gm X).H 1 ⧸ (nsmulAddMonoidHom (α := (Gm X).H 1) n).range) ≃+ (mu X n).H 2 :=
  (@QuotientAddGroup.quotientAddEquivOfEq _ _ _ _ (AddSubgroup.normal_of_isAddCommutative _)
    (AddSubgroup.normal_of_isAddCommutative _) (range_H_nsmul n)).trans (cokerMu c n hn)

omit [IsProper c] in
include c hn in

theorem H_mu_subsingleton (m : ℕ) : Subsingleton ((mu X n).H (m + 3)) :=
  H_subsingleton_of_acyclic (Kummer.shortExact n (isUnit_natCast c n hn)) (m + 1)
    (WeilConjectures.Etale.H_Gm_subsingleton_of_two_le c (m + 1)) (WeilConjectures.Etale.H_Gm_subsingleton_of_two_le c m)

end WeilConjectures.Etale


