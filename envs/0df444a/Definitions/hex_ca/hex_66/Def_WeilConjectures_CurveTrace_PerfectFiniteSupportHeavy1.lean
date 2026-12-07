-- Prove2me | Definitions.hex_ca.hex_66.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy1
-- name    : WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:39.602917+00:00
-- url     : https://prove2.me/theorems/ca66a448-a458-5aca-a827-31a6e5b30558
-- title:
--   Finite $H^0$ for sheaves supported on finitely many closed points
-- statement:
--   On a smooth integral curve over an algebraically closed field, a sheaf supported on a finite set of closed points with finite sections at closed points has finite $H^0$ (`finite_H_zero_of_suppIn`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Theorems.hex_d8.hex_28.Thm_WeilConjectures_TraceFormula_Finiteness_suppIn_shriek
import Definitions.hex_18.hex_ac.Def_WeilConjectures_CurveTrace_PerfectFiniteSupport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite $H^0$ for sheaves supported on finitely many closed points -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

variable {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

include c in

theorem finite_H_zero_of_suppIn (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∀ T : SmallEtaleAbelianSheaf X, SuppIn T S → FinitePointSections T → Finite (T.H 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro T hT _
    have := subsingleton_H_of_isZero (isZero_of_subsingleton_sections fun V =>
      hT V fun v => by simp) 0
    exact Finite.of_subsingleton
  | insert x S hxS ih =>
    intro T hT hpt
    have hx : IsClosed ({x} : Set X) := hS x (Finset.mem_insert_self _ _)
    have : IsClosedImmersion (X.fromSpecResidueField x) :=
      isClosed_singleton_iff_isClosedImmersion.mp hx
    let i := X.fromSpecResidueField x
    have hi : Set.range i = {x} := Scheme.range_fromSpecResidueField x
    have hSE := WeilConjectures.Etale.excision_shortExact i T
    have : Mono (excisionComplex i T).f := hSE.mono_f
    have : Finite ((excisionComplex i T).X₁.H 0) :=
      ih (fun y hy => hS y (Finset.mem_insert_of_mem hy)) _
        (WeilConjectures.TraceFormula.Finiteness.suppIn_shriek i hi (by simpa using hT))
        (finitePointSections_of_mono (excisionComplex i T).f hpt)
    have : Finite (((smallEtalePullback i).obj T).H 0) := hpt x hx
    have : Finite ((excisionComplex i T).X₃.H 0) :=
      (HClosedEquiv i _ 0).toEquiv.finite_iff.2 this
    exact finite_H_middle hSE 0

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

end WeilConjectures.CurveTrace


