-- Prove2me | Definitions.hex_94.hex_39.Def_WeilConjectures_P1Proper_JShriekHeavy2
-- name    : WeilConjectures_P1Proper_JShriekHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:53:31.491158+00:00
-- url     : https://prove2.me/theorems/94399e3d-d2eb-593a-88e2-a84d067d7992
-- title:
--   Higher direct images of an extension by zero
-- statement:
--   Let $f:\bar X\to V$, $i:D\to\bar X$ a closed immersion with $f\circ i$ finite étale, and $j$ the open complement. For $F$ finite locally constant with `RqLcc f F`, $R^qf_*(j_!j^*F)$ is finite locally constant for every $q$; in particular for $F=\underline M$, $M$ finite.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.Etale.excision_shortExact` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.6 (tag 03RX), p. 101. Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 16.6 (tag 05TE), p. 58. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Definitions.hex_e6.hex_7c.Def_WeilConjectures_P1Proper_JShriekHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images of an extension by zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject

namespace WeilConjectures.P1Proper.JShriek

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section AbelianLemma

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {A B C D E : 𝒜} (a : A ⟶ B) (b : B ⟶ C)
  (c : C ⟶ D) (d : D ⟶ E) (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (hcd : c ≫ d = 0)

end AbelianLemma

section N24Main

variable {Xb V D : Scheme.{u}} (f : Xb ⟶ V) (i : D ⟶ Xb) [IsClosedImmersion i]
  [IsFinite (i ≫ f)] [AlgebraicGeometry.Etale (i ≫ f)]

theorem isFiniteLocallyConstant_higherDirectImage_shriek (F : SmallEtaleAbelianSheaf Xb)
    (hF : IsFiniteLocallyConstant F) (hR : RqLcc f F) (q : ℕ) :
    IsFiniteLocallyConstant ((higherDirectImage f q).obj ((excisionComplex i F).X₁)) := by
  have hS := excision_shortExact i F
  have h3 : ∀ m, IsFiniteLocallyConstant ((higherDirectImage f m).obj (excisionComplex i F).X₃) :=
    isFiniteLocallyConstant_higherDirectImage_pushforward f i (isFiniteLocallyConstant_pullback i hF)
  cases q with
  | zero =>
    have : Mono (excisionComplex i F).f := hS.mono_f
    have hm := mono_higherDirectImage_zero_map f (excisionComplex i F).f
    have h₂ : (ShortComplex.mk (0 : (0 : SmallEtaleAbelianSheaf V) ⟶ _)
        ((higherDirectImage f 0).map (excisionComplex i F).f) (by simp)).Exact :=
      (ShortComplex.exact_iff_mono _ rfl).2 hm
    exact isFiniteLocallyConstant_of_exact₅ (0 : (0 : SmallEtaleAbelianSheaf V) ⟶ 0) 0 _ _
      (by simp) (by simp) ((excisionComplex i F).map (higherDirectImage f 0)).zero
      (ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)) h₂ (exact₂ f hS 0)
      (isFiniteLocallyConstant_zero V) (isFiniteLocallyConstant_zero V) (hR 0) (h3 0)
  | succ n =>
    exact isFiniteLocallyConstant_of_exact₅ _ _ _ _ (sc₃ f hS n).zero (sc₁ f hS n).zero
      ((excisionComplex i F).map (higherDirectImage f (n + 1))).zero (exact₃ f hS n)
      (exact₁ f hS n) (exact₂ f hS (n + 1)) (hR n) (h3 n) (hR (n + 1)) (h3 (n + 1))

theorem isFiniteLocallyConstant_higherDirectImage_shriek_const (M : Ab.{u + 1}) [Finite (ToType M)]
    (hR : RqLcc f (const Xb M)) (q : ℕ) :
    IsFiniteLocallyConstant ((higherDirectImage f q).obj ((shriek (jCompl i)).obj (const _ M))) :=
  (isFiniteLocallyConstant_iso ((higherDirectImage f q).mapIso (shriekConstIso i M))).mpr
    (isFiniteLocallyConstant_higherDirectImage_shriek f i (const Xb M)
      (isFiniteLocallyConstant_constant Xb M) hR q)

end N24Main

end WeilConjectures.P1Proper.JShriek


