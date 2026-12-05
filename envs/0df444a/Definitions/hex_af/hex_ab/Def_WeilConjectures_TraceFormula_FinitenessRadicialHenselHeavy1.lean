-- Prove2me | Definitions.hex_af.hex_ab.Def_WeilConjectures_TraceFormula_FinitenessRadicialHenselHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessRadicialHenselHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:27.106804+00:00
-- url     : https://prove2.me/theorems/afab9230-3e1e-5c68-8b95-6d02190ae8a5
-- title:
--   Base change when strict henselizations are universally homeomorphic
-- statement:
--   Under `PsiUnivHomeoHyp g`, the base change map of higher direct images along the pullback square $h$ over $g$ is an isomorphism (`isIso_higherDirectImageBaseChange_of_psi`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b0.hex_34.Thm_WeilConjectures_TraceFormula_Finiteness_bijective_sheafFiber_higherDirectImageBaseChange_of_psi

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change when strict henselizations are universally homeomorphic -/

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

theorem isIso_higherDirectImageBaseChange_of_psi (hH : PsiUnivHomeoHyp g) (q : ℕ)
    (G : SmallEtaleAbelianSheaf Y) : IsIso (higherDirectImageBaseChange h q G) := by
  have hP := isConservative_pointSmallEtale_ulift (fun t : X' ↦ algPt X' t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, algPt_default X' t⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun t : X' ↦
      Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt X' t)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{u + 1}).map (higherDirectImageBaseChange h q G)) := by
    rintro ⟨_, ⟨t⟩⟩
    change IsIso ((Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt X' t))).sheafFiber.map
      (higherDirectImageBaseChange h q G))
    rw [isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    exact WeilConjectures.TraceFormula.Finiteness.bijective_sheafFiber_higherDirectImageBaseChange_of_psi h hH (algPt X' t) q G
  exact (hP.jointlyReflectIsomorphisms Ab.{u + 1}).isIso _

end Main

end WeilConjectures.TraceFormula.Finiteness


