-- Prove2me | Definitions.hex_fe.hex_62.Def_WeilConjectures_CurveTrace_LccShriekTransportHeavy2
-- name    : WeilConjectures_CurveTrace_LccShriekTransportHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:59:51.717965+00:00
-- url     : https://prove2.me/theorems/fe6226b9-1fc7-525c-ad2e-9a9c0e7eeb53
-- title:
--   Extension by zero of a finite constant sheaf from an open of a curve has finite cohomology
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed, $i:Z\to X$ closed with $Z$ finite over $k$ and $j$ an open immersion onto $X\setminus Z$. For a finite group $M$ killed by $n$ invertible in $k$, $H^q(X,j_!\underline M)$ is finite (`finite_H_shriek_constant`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 83.6 (tag 0GJA): the statements of Situation 83.1 hold for $F$ iff they hold for $j_!j^{-1}F$, $j$ a dense open immersion, p. 154. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_27.hex_2a.Thm_WeilConjectures_CurveTrace_finite_Hc_constant_finite
import Definitions.hex_d9.hex_0c.Def_WeilConjectures_CurveTrace_LccShriekTransportHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero of a finite constant sheaf from an open of a curve has finite cohomology -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {Y U X : Scheme.{0}}

variable [IsIntegral X] {Z : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

include c in

theorem finite_H_shriek_constant (j : Y ⟶ X) [IsOpenImmersion j]
    (hr : Set.range j = (Set.range i)ᶜ) (n : ℕ) (hn : (n : k) ≠ 0)
    (M : Ab.{1}) [Finite (ToType M)] (hM : ∀ m : ToType M, n • m = 0) (q : ℕ) :
    Finite (((shriek j).obj (const Y M)).H q) := by
  have := WeilConjectures.CurveTrace.finite_Hc_constant_finite c i n hn M hM q
  have hr' : Set.range j = Set.range (jCompl i) := by
    change Set.range j = Set.range (openCompl i).ι
    rw [Scheme.Opens.range_ι]
    exact hr
  let e := shriekConstIsoOfRangeEq j (jCompl i) hr' M ≪≫
    (shriek (jCompl i)).mapIso (constIso (jCompl i) M).symm ≪≫
    (shriek (jCompl i)).mapIso ((restrIsoPullback (jCompl i)).app (const X M)).symm
  exact (hIso e q).toEquiv.finite_iff.2 this

end WeilConjectures.CurveTrace


