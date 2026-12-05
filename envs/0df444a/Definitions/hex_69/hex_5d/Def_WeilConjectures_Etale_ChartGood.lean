-- Prove2me | Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood
-- name    : WeilConjectures_Etale_ChartGood
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:26.245905+00:00
-- url     : https://prove2.me/theorems/695d4db8-0336-53ca-8f7e-bfb0c4d8f073
-- title:
--   Good charts and chains of charts differing in one coordinate
-- statement:
--   For a $K$-algebra $B$ and a $K$-algebra map $h:K[x_1,\dots,x_d]\to B$: `ChartGood h` says that $\operatorname{Spec}(h)$ is flat, locally quasi-finite and locally of finite presentation; `ChartStep h h'` says that $h$ and $h'$ are good and agree on all coordinates but one; `ChartChain` is the reflexive–transitive closure of `ChartStep`.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.10, pp. 141–142. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Good charts and chains of charts differing in one coordinate -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- `Spec h` is flat, locally quasi-finite and locally of finite presentation. -/
def ChartGood {K : Type} [Field K] {B : Type} [CommRing B] [Algebra K B] {d : ℕ}
    (h : MvPolynomial (Fin d) K →ₐ[K] B) : Prop :=
  Flat (Spec.map (CommRingCat.ofHom h.toRingHom)) ∧
    LocallyQuasiFinite (Spec.map (CommRingCat.ofHom h.toRingHom)) ∧
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom h.toRingHom))

/-- `h` and `h'` are good charts that agree on all coordinates except possibly one. -/
def ChartStep {K : Type} [Field K] {B : Type} [CommRing B] [Algebra K B] {d : ℕ}
    (h h' : MvPolynomial (Fin d) K →ₐ[K] B) : Prop :=
  ChartGood h ∧ ChartGood h' ∧ ∃ i : Fin d, ∀ j : Fin d, j ≠ i → h (MvPolynomial.X j) = h' (MvPolynomial.X j)

/-- The reflexive–transitive closure of `ChartStep`. -/
def ChartChain {K : Type} [Field K] {B : Type} [CommRing B] [Algebra K B] {d : ℕ} :
    (MvPolynomial (Fin d) K →ₐ[K] B) → (MvPolynomial (Fin d) K →ₐ[K] B) → Prop :=
  Relation.ReflTransGen ChartStep

end WeilConjectures.Etale


