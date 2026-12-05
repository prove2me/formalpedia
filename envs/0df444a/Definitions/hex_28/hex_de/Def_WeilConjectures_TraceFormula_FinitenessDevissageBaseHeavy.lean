-- Prove2me | Definitions.hex_28.hex_de.Def_WeilConjectures_TraceFormula_FinitenessDevissageBaseHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageBaseHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:57:34.477024+00:00
-- url     : https://prove2.me/theorems/28defeae-0c47-5c88-9177-b0d6e26f1dc5
-- title:
--   Stalks of high direct images of an extension by zero on the projective line
-- statement:
--   For $L$ finite locally constant on $\mathbb P^1_A\setminus D_0$ killed by $n$ invertible in $A$: the sheaves $R^{q+3}\pi_*j_!L$ have finite stalks and bijective specialization maps (`finiteStalks_shriek`, `spBijective_shriek`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_01.hex_f5.Thm_WeilConjectures_TraceFormula_Finiteness_subsingleton_stalk_shriek
import Definitions.hex_67.hex_0b.Def_WeilConjectures_TraceFormula_FinitenessDevissageBase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of high direct images of an extension by zero on the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Generic

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)] {κ : Type} [Field κ] {y : Spec (.of κ) ⟶ Spec (.of A)}
  {h : P1 κ ⟶ P1 A}

end Generic

section Main

open WeilConjectures.HigherDirectImage.Curve WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.ProperBaseChangeP1

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)]
  (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme) (hL : IsFiniteLocallyConstant L)
  (n : ℕ) (hn : IsUnit (n : A)) (hnL : n • 𝟙 L = 0)

include K hL hn hnL in

theorem finiteStalks_shriek (q : ℕ) :
    FiniteStalks ((higherDirectImage (P1.π A) (q + 3)).obj ((shriek (jCompl i0)).obj L)) := by
  intro Ω _ _ s
  have := WeilConjectures.TraceFormula.Finiteness.subsingleton_stalk_shriek K i0 L hL n hn hnL s q
  exact Finite.of_subsingleton

include K hL hn hnL in

theorem spBijective_shriek (q : ℕ) :
    SpBijective ((higherDirectImage (P1.π A) (q + 3)).obj ((shriek (jCompl i0)).obj L)) := by
  intro Ω Ω' _ _ _ _ s t α
  have := WeilConjectures.TraceFormula.Finiteness.subsingleton_stalk_shriek K i0 L hL n hn hnL s q
  have := WeilConjectures.TraceFormula.Finiteness.subsingleton_stalk_shriek K i0 L hL n hn hnL t q
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end Main

end WeilConjectures.TraceFormula.Finiteness


