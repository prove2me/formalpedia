-- Prove2me | Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction
-- name    : WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:33:19.899915+00:00
-- url     : https://prove2.me/theorems/2b74f55a-d41d-5b85-bc64-3091532ae0bf
-- title:
--   Reduction of a compactified curve and the maps between compactly supported $H^2$
-- statement:
--   For a scheme $X$, `reduction X` is $X_{\mathrm{red}}$ (the closed subscheme of the nilradical) with its inclusion. For an open immersion $j:X\to P$, `reducedOpen j` is $X\times_PP_{\mathrm{red}}$ with its maps to $P_{\mathrm{red}}$ and to $X$, and `HcTwo j n` is $H^2(P,j_!\mu_n)$.\n\n* `muRestriction f n` is the canonical map $f^*\mu_{n,Y}\to\mu_{n,X}$.\n* `reductionRestriction j n` is the restriction $H^2(P,j_!\mu_n)\to H^2(P_{\mathrm{red}},j'_!\mu_n)$ along $P_{\mathrm{red}}\to P$ (through the base change of $j_!$).\n* `forgetSupport j n` is $H^2(P,j_!\mu_n)\to H^2(P,\mu_n)$ induced by the counit $j_!j^*\to\mathrm{id}$, when $j^*\mu_{n,P}\to\mu_{n,X}$ is an isomorphism.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3, p. 306; Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.12.7 (tag 0356), p. 22; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 59.45.2 (tag 04DZ), p. 65. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reduction of a compactified curve and the maps between compactly supported $H^2$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The reduction of `X`: the closed subscheme cut out by the nilradical. -/
abbrev reduction (X : Scheme.{0}) : Scheme.{0} := X.nilradical.subscheme
/-- The closed immersion of the reduction of `X` into `X`. -/
abbrev reductionInclusion (X : Scheme.{0}) : reduction X ⟶ X := X.nilradical.subschemeι

/-- The pullback of the open immersion `j : X ⟶ P` to the reduction of `P`. -/
abbrev reducedOpen {X P : Scheme.{0}} (j : X ⟶ P) := pullback j (reductionInclusion P)
/-- The open immersion `X ×_P P_red ⟶ P_red`. -/
abbrev reducedOpenMap {X P : Scheme.{0}} (j : X ⟶ P) : reducedOpen j ⟶ reduction P :=
  pullback.snd j (reductionInclusion P)
/-- The projection `X ×_P P_red ⟶ X`. -/
abbrev reducedSourceMap {X P : Scheme.{0}} (j : X ⟶ P) : reducedOpen j ⟶ X :=
  pullback.fst j (reductionInclusion P)

/-- `H²(P, j_! μ_n)`, the second compactly supported cohomology of `X` with coefficients `μ_n`. -/
abbrev HcTwo {X P : Scheme.{0}} (j : X ⟶ P) [hOpen : IsOpenImmersion j]
    (n : ℕ) := (compactH j 2).obj (WeilConjectures.Etale.mu X n)

/-- The canonical map `f^* μ_n ⟶ μ_n` of sheaves of `n`-th roots of unity. -/
def muRestriction {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) :
    (smallEtalePullback f).obj (WeilConjectures.Etale.mu Y n) ⟶
      WeilConjectures.Etale.mu X n := flat f (betaMu f n)

/-- Restriction `H²(P, j_! μ_n) →+ H²(P_red, j'_! μ_n)` along the reduction of `P`, through the base change isomorphism of `j_!`. -/
def reductionRestriction {X P : Scheme.{0}} (j : X ⟶ P) [hOpen : IsOpenImmersion j]
    (n : ℕ) : HcTwo j n →+ HcTwo (reducedOpenMap j) n :=
  (Sheaf.H.map ((shriek (reducedOpenMap j)).map
      (muRestriction (reducedSourceMap j) n)) 2).comp
    ((Sheaf.H.map ((shriekCartesianIso j (reductionInclusion P)
      (reducedSourceMap j) (reducedOpenMap j)
      (IsPullback.of_hasPullback j (reductionInclusion P))).hom.app
        (WeilConjectures.Etale.mu X n)) 2).comp
      (pullbackCoeff (reductionInclusion P)
        ((smallEtalePullbackPushforwardAdjunction (reductionInclusion P)).unit.app
          ((shriek j).obj (WeilConjectures.Etale.mu X n))) 2))

/-- The map `H²(P, j_! μ_n) →+ H²(P, μ_n)` induced by the counit `j_! j^* ⟶ 𝟭`, when `j^* μ_n ⟶ μ_n` is an isomorphism. -/
def forgetSupport {X P : Scheme.{0}} (j : X ⟶ P) [hOpen : IsOpenImmersion j]
    (n : ℕ) [hMu : IsIso (muRestriction j n)] :
    HcTwo j n →+ (WeilConjectures.Etale.mu P n).H 2 :=
  Sheaf.H.map
    ((shriek j).map ((asIso (muRestriction j n)).inv ≫
      ((restrIsoPullback j).app (WeilConjectures.Etale.mu P n)).inv) ≫
        (shriekAdj j).counit.app (WeilConjectures.Etale.mu P n)) 2

end WeilConjectures.CurveTrace.Nonreduced


