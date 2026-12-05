-- Prove2me | Definitions.hex_82.hex_30.Def_WeilConjectures_Etale_ChartTraceIsoConclusionHeavy
-- name    : WeilConjectures_Etale_ChartTraceIsoConclusionHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T01:11:57.429454+00:00
-- url     : https://prove2.me/theorems/8230fb44-4ead-5ae8-9584-4db3002ad36c
-- title:
--   Existence of a local chart on which the chart trace is an isomorphism
-- statement:
--   For $\pi:S\to\operatorname{Spec}K$ ($K$ algebraically closed), $d$, $f:X\to S$ and $x\in X$, `ChartTraceIsoConclusion π d f x` says: there are a finitely generated $K$-algebra $B$, an affine Noetherian $U$ étale over $X$ through a point over $x$, $\operatorname{Spec}B$ étale over $S$ compatibly, and an étale quasi-finite chart $u:U\to\mathbb A^d_B$ over $U\to\operatorname{Spec}B$, such that for every prime $\ell$ invertible in $K$, all locally projective models $a$, $C$, $c$ and every $\nu$, the chart trace `relativeChartAt` at $\nu$ is an isomorphism.\n\n**Formalization Note.** This bundle holds only this proposition; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.6–1.11, pp. 139–143; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 c), pp. 359–360. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Existence of a local chart on which the chart trace is an isomorphism -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- There is an étale neighbourhood of `x` with an étale quasi-finite chart to affine `d`-space over an étale `Spec B` over `S`, on which every chart trace `relativeChartAt` is an isomorphism at every level. -/
def ChartTraceIsoConclusion {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}} (π : S ⟶ Spec (.of K))
    (d : ℕ) (f : X ⟶ S) (x : X) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
    (U : Scheme.{0}) (_ : IsAffine U) (_ : TopologicalSpace.NoetherianSpace U)
    (toX : U ⟶ X) (_ : Etale toX) (toS : Spec (.of B) ⟶ S) (_ : Etale toS) (xB : U ⟶ Spec (.of B))
    (u : U ⟶ Spec (.of (MvPolynomial (Fin d) B))) (_ : Etale u) (_ : LocallyQuasiFinite u)
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin d) B))) = xB) (y : U),
    toX y = x ∧ toX ≫ f = xB ≫ toS ∧ toS ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K B)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
      (C : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin d) B)))))
      (hC : LocallyProjective K C.p) (c : Model xB) (hc : LocallyProjective K c.p) (ν : ℕ),
      IsIso ((relativeChartAt ℓ hℓ B d u a ha C hC hu c hc).app ν)

end WeilConjectures.Etale


