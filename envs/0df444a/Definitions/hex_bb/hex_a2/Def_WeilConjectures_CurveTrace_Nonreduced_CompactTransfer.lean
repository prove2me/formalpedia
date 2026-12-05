-- Prove2me | Definitions.hex_bb.hex_a2.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransfer
-- name    : WeilConjectures_CurveTrace_Nonreduced_CompactTransfer
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:11:31.623304+00:00
-- url     : https://prove2.me/theorems/bba2fed4-a227-5c04-a4ad-6877208a3184
-- title:
--   Coefficient maps for transfers of compactly supported $H^2$
-- statement:
--   * For $u:X\to Y$, an open $j_Y:Y\to P$ and $j:X\to Q$, $p:Q\to P$ with $pj=j_Yu$, `transferCoeff` is $(pj)^*j_{Y!}\mu_n\cong u^*j_Y^*j_{Y!}\mu_n\cong u^*\mu_{n,Y}\to\mu_{n,X}$.\n* `reductionRestrictionCoeff j G` is the restriction $H^2(Q,j_!G)\to H^2(Q_{\mathrm{red}},j'_!G')$ to the reduction (through the base change of $j_!$).\n* `reducedModelCoeff` identifies the pullback of $(pj)^*F$ to $X\times_QQ_{\mathrm{red}}$ with the pullback of $F$ along the composite map to $P$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3, p. 306, and Lemma 1.1.5, pp. 307–309. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace
import Definitions.hex_9f.hex_70.Def_WeilConjectures_Etale_TraceFlatSupportTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Coefficient maps for transfers of compactly supported $H^2$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK (compactH)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The map `(j ≫ p)^* j_Y! μ_n ⟶ μ_n` through `u^*` and the inverse unit of `j_Y! ⊣ j_Y^*`. -/
def transferCoeff {X Y Q P : Scheme.{0}} (u : X ⟶ Y) (jY : Y ⟶ P) [IsOpenImmersion jY]
    (j : X ⟶ Q) (p : Q ⟶ P) (h : j ≫ p = u ≫ jY) (n : ℕ) :
    (smallEtalePullback (j ≫ p)).obj ((shriek jY).obj (mu Y n)) ⟶ mu X n :=
  eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj ((shriek jY).obj (mu Y n))) h) ≫
    (smallEtalePullbackComp u jY).hom.app _ ≫
    (smallEtalePullback u).map ((restrIsoPullback jY).inv.app _ ≫
      inv ((shriekAdj jY).unit.app (mu Y n))) ≫
    muRestriction u n

/-- Restriction `H²(Q, j_! G) →+ H²(Q_red, j'_! G')` to the reduction, through the base change isomorphism of `j_!`. -/
def reductionRestrictionCoeff {X Q : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j]
    (G : SmallEtaleAbelianSheaf X) :
    (compactH j 2).obj G →+
      (compactH (reducedOpenMap j) 2).obj ((smallEtalePullback (reducedSourceMap j)).obj G) :=
  (Sheaf.H.map ((shriekCartesianIso j (reductionInclusion Q)
      (reducedSourceMap j) (reducedOpenMap j)
      (IsPullback.of_hasPullback j (reductionInclusion Q))).hom.app G) 2).comp
    (pullbackCoeff (reductionInclusion Q)
      ((smallEtalePullbackPushforwardAdjunction (reductionInclusion Q)).unit.app
        ((shriek j).obj G)) 2)

/-- Identification of the pullback of `(j ≫ p)^* F` to `X ×_Q Q_red` with the pullback of `F` along the composite map. -/
def reducedModelCoeff {X Q P : Scheme.{0}} (j : X ⟶ Q) (p : Q ⟶ P) (F : SmallEtaleAbelianSheaf P) :
    (smallEtalePullback (reducedSourceMap j)).obj ((smallEtalePullback (j ≫ p)).obj F) ⟶
      (smallEtalePullback (reducedOpenMap j ≫ reductionInclusion Q ≫ p)).obj F :=
  (smallEtalePullbackComp (reducedSourceMap j) (j ≫ p)).inv.app F ≫
    eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj F)
      (by rw [← Category.assoc, pullback.condition, Category.assoc]))

end WeilConjectures.CurveTrace.Nonreduced


