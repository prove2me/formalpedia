-- Prove2me | Definitions.hex_18.hex_57.Def_WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeff
-- name    : WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeff
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:30:02.046287+00:00
-- url     : https://prove2.me/theorems/1857b8cb-90fb-5024-92d4-3660035755f6
-- title:
--   Restriction of $p_*j_!(pj)^*F$ to the reduction
-- statement:
--   For an open immersion $j:X\to Q$, $p:Q\to P$ and a sheaf $F$ on $P$, `reducedTransferCoeff` is $p_*$ of the unit for the reduction $Q_{\mathrm{red}}\to Q$, followed by the base change of $j_!$ and the restriction of $(pj)^*F$ to $X\times_QQ_{\mathrm{red}}$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.5 and its proof, pp. 307–309; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 59.45.2 (tag 04DZ), p. 65. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_a2.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransfer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of $p_*j_!(pj)^*F$ to the reduction -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.CurveTrace.Nonreduced

/-- The map `p_* j_! (j ≫ p)^* F ⟶ (Q_red → P)_* j'_! (…)^* F` given by restriction to the reduction of `Q`. -/
def reducedTransferCoeff {X Q P : Scheme.{0}} (j : X ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P)
    (F : SmallEtaleAbelianSheaf P) :
    (smallEtalePushforward p).obj ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)) ⟶
      (smallEtalePushforward (reductionInclusion Q ≫ p)).obj
        ((shriek (reducedOpenMap j)).obj
          ((smallEtalePullback (reducedOpenMap j ≫ reductionInclusion Q ≫ p)).obj F)) :=
  (smallEtalePushforward p).map
      ((smallEtalePullbackPushforwardAdjunction (reductionInclusion Q)).unit.app
          ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj F)) ≫
        (smallEtalePushforward (reductionInclusion Q)).map
          ((shriekCartesianIso j (reductionInclusion Q) (reducedSourceMap j) (reducedOpenMap j)
              (IsPullback.of_hasPullback j (reductionInclusion Q))).hom.app
              ((smallEtalePullback (j ≫ p)).obj F) ≫
            (shriek (reducedOpenMap j)).map (reducedModelCoeff j p F))) ≫
    (smallEtalePushforwardComp (reductionInclusion Q) p).hom.app _

end WeilConjectures.CurveTrace.Nonreduced


