-- Prove2me | Definitions.hex_33.hex_c1.Def_WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeffHeavy
-- name    : WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeffHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:33:39.887466+00:00
-- url     : https://prove2.me/theorems/33c1a1b6-0e91-517e-b330-e2dbd48816be
-- title:
--   Geometric points factor through the reduction
-- statement:
--   For a field $\Omega$ and $t:\operatorname{Spec}\Omega\to Q$, `reducedLift t` is a lift of $t$ through $Q_{\mathrm{red}}\to Q$. For $j:X\to Q$, $p:Q\to P$ and $s:\operatorname{Spec}\Omega\to P$, `reducedFibPtEquiv` is the bijection between the points of $X$ over $s$ and those of $X\times_QQ_{\mathrm{red}}$ over $s$.\n\n**Formalization Note.** This bundle holds only these two constructions; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.12.7 (tag 0356), p. 22. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a7.hex_b4.Thm_WeilConjectures_TraceFormula_Finiteness_exists_lift_of_isReduced
import Definitions.hex_18.hex_57.Def_WeilConjectures_CurveTrace_Nonreduced_ReducedTransferCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric points factor through the reduction -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


namespace WeilConjectures.CurveTrace.Nonreduced

/-- A lift of `t : Spec Ω ⟶ Q` through the reduction of `Q`. -/
def reducedLift {Q : Scheme.{0}} {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ Q) :
    Spec (.of Ω) ⟶ reduction Q :=
  (WeilConjectures.TraceFormula.Finiteness.exists_lift_of_isReduced (reductionInclusion Q) t (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.support_nilradical]
    trivial)).choose

/-- The lift composed with the inclusion of the reduction is `t`. -/
theorem reducedLift_fac {Q : Scheme.{0}} {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ Q) :
    reducedLift t ≫ reductionInclusion Q = t :=
  (WeilConjectures.TraceFormula.Finiteness.exists_lift_of_isReduced (reductionInclusion Q) t (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.support_nilradical]
    trivial)).choose_spec

/-- Points of `X` over `s` correspond to points of `X ×_Q Q_red` over `s`. -/
def reducedFibPtEquiv {X Q P : Scheme.{0}} (j : X ⟶ Q) (p : Q ⟶ P) {Ω : Type} [Field Ω]
    (s : Spec (.of Ω) ⟶ P) :
    FibPt (j ≫ p) s ≃ FibPt (reducedOpenMap j ≫ reductionInclusion Q ≫ p) s where
  toFun t := ⟨pullback.lift t.val (reducedLift (t.val ≫ j)) (reducedLift_fac _).symm, by
    have h := t.property
    rw [← Category.assoc, pullback.lift_snd, ← Category.assoc, reducedLift_fac, Category.assoc]
    exact h⟩
  invFun t := ⟨t.val ≫ reducedSourceMap j, by
    have h := t.property
    rw [Category.assoc, ← Category.assoc (reducedSourceMap j), pullback.condition]
    simpa only [Category.assoc] using h⟩
  left_inv t := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv t := by
    refine Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _) ?_)
    rw [pullback.lift_snd]
    rw [← cancel_mono (reductionInclusion Q), reducedLift_fac, Category.assoc, Category.assoc,
      pullback.condition]

end WeilConjectures.CurveTrace.Nonreduced


