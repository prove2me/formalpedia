-- Prove2me | Definitions.hex_1d.hex_b7.Def_WeilConjectures_CurveTrace_TracePointAux
-- name    : WeilConjectures_CurveTrace_TracePointAux
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:09:48.176443+00:00
-- url     : https://prove2.me/theorems/1db7e4d2-6a45-5923-9aea-7af63beeab16
-- title:
--   Frobenius on the total model over a finite base
-- statement:
--   `pointStrictFrobenius`: for $c$ finite, the chain map induced by Frobenius on global sections of the total resolution.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Definition 3.4 (tag 03SQ): the geometric Frobenius $\pi_X$ and its base change to $X_{\bar k}$, p. 3. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_18.hex_86.Def_WeilConjectures_CurveTrace_TracePointDerivedSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Frobenius on the total model over a finite base -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Frobenius

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Frobenius on global sections of the total resolution over a finite base. -/
abbrev pointStrictFrobenius (P : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :=
  strictPullbackMap (nativeSections (geom c) n) (coefficientPullback n (inv (tauSigma p c)))
    (nativeSections (geom c) n) (nativeSectionsPullbackIso n (inv (tauSigma p c))).hom
    (shriekPullPlus n c j P m) _ _ (Iso.refl _) (shriekPullBetaPlus n p c j P m)

end Frobenius

section FrobeniusPow

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end FrobeniusPow

section StalkGeneral

variable (n : ℕ) {V Y W : Scheme.{0}} (i : V ⟶ Y) [IsOpenImmersion i] (π : V ⟶ W)

local instance fibreAdditiveAux {T : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ T) : (sf (Scheme.pointSmallEtale s)).Additive :=
  Functor.additive_of_preserves_binary_products _

end StalkGeneral

end WeilConjectures.CurveTrace.Trace


