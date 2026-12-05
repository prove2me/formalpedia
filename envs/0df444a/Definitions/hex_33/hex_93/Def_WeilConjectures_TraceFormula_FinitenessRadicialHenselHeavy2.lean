-- Prove2me | Definitions.hex_33.hex_93.Def_WeilConjectures_TraceFormula_FinitenessRadicialHenselHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessRadicialHenselHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:38:57.691615+00:00
-- url     : https://prove2.me/theorems/33930e75-f205-59eb-8961-d66ffc330035
-- title:
--   Higher direct images of the projective line under radicial base change
-- statement:
--   For a finite radicial extension $R\to B$ of a domain, the base change map of $R^q\pi_*G$ from $\mathbb P^1_R$ to $\mathbb P^1_B$ is an isomorphism (`isIso_higherDirectImageBaseChange_P1_of_isFiniteRadicialExt`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_9c.hex_3a.Thm_WeilConjectures_TraceFormula_Finiteness_psiUnivHomeoHyp_of_isFiniteRadicialExt
import Definitions.hex_af.hex_ab.Def_WeilConjectures_TraceFormula_FinitenessRadicialHenselHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images of the projective line under radicial base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

section Sandwich

variable {N : ℕ} {X X' : Scheme.{0}} (g : X' ⟶ X) (fX : X ⟶ Spec (.of (ZMod p))) (k : X ⟶ X')
  {FX : X ⟶ X} {FX' : X' ⟶ X'} (hFX : IsFrobPow p N fX FX) (hFX' : IsFrobPow p N (g ≫ fX) FX')
  (hk : k ≫ g = FX) (hk' : g ≫ k = FX')
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

end Sandwich

section Main

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

end Main

theorem isIso_higherDirectImageBaseChange_P1_of_isFiniteRadicialExt {R B : Type} [CommRing R]
    [IsDomain R] [CommRing B] [Algebra R B] (hE : IsFiniteRadicialExt R B (ringExpChar R))
    (q : ℕ) (G : SmallEtaleAbelianSheaf (P1 R)) :
    IsIso (higherDirectImageBaseChange (P1.isPullback_bcMap R B) q G) :=
  isIso_higherDirectImageBaseChange_of_psi (P1.isPullback_bcMap R B)
    (WeilConjectures.TraceFormula.Finiteness.psiUnivHomeoHyp_of_isFiniteRadicialExt hE) q G

end WeilConjectures.TraceFormula.Finiteness


