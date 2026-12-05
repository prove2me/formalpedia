-- Prove2me | Definitions.hex_87.hex_78.Def_WeilConjectures_TraceFormula_FinitenessNormalRadHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessNormalRadHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:43.361685+00:00
-- url     : https://prove2.me/theorems/8778d883-9490-5c8b-9c4e-10a63f134605
-- title:
--   Spreading a generically good compactification
-- statement:
--   Under `NormalizationFiniteHyp`, a generically good compactification becomes good after inverting some $c$ (`goodCompactification_of_genericGood`); hence `RadicialGenericHyp` implies `RadicialSmoothHyp`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_9c.hex_4c.Thm_WeilConjectures_TraceFormula_Finiteness_RadicialData_exists_isUnit
import Theorems.hex_c1.hex_39.Thm_WeilConjectures_TraceFormula_Finiteness_exists_ne_zero_forall_isPullback
import Definitions.hex_7e.hex_86.Def_WeilConjectures_TraceFormula_FinitenessNormalRadBCHeavy
import Definitions.hex_5e.hex_db.Def_WeilConjectures_TraceFormula_FinitenessNormalRad

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Spreading a generically good compactification -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

universe u

section Generic

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]
  (B : Type) [CommRing B] [Algebra A B]

variable [IsDomain B] [IsNoetherianRing B]

end Generic

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange in

theorem goodCompactification_of_genericGood (hNF : NormalizationFiniteHyp) {K : Type} [Field K]
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] {U' : Scheme.{0}}
    (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p] {a : A} (ha : a ≠ 0)
    (R : RadicialData K A a) (hG : GenericGood i0 p R.A') :
    ∃ (c : A) (_ : a * c ≠ 0) (R' : RadicialData K A (a * c)), GoodCompactification i0 p R'.A' := by
  have : IsReduced (U'B i0 p R.A') := isReduced_U'B i0 p R.A'
  have : IsFinite (πB i0 p R.A') := hNF K R.A' (pB i0 p R.A' ≫ jB i0 R.A')
  have : IsProper (hB i0 p R.A') := inferInstance
  obtain ⟨hsmgen, Z, i, hci, hrange, hetgen⟩ := hG
  obtain ⟨b₁, hb₁, H₁⟩ := WeilConjectures.TraceFormula.Finiteness.exists_ne_zero_forall_isPullback (@SmoothOfRelativeDimension 1)
    (hB i0 p R.A') hsmgen
  have : IsProper (i ≫ hB i0 p R.A') := inferInstance
  obtain ⟨b₂, hb₂, H₂⟩ := WeilConjectures.TraceFormula.Finiteness.exists_ne_zero_forall_isPullback @Etale (i ≫ hB i0 p R.A') hetgen
  obtain ⟨c, hc0, hc, hu⟩ := (WeilConjectures.TraceFormula.Finiteness.RadicialData.exists_isUnit R) ha (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
  rw [map_mul] at hu
  have hu₁ := isUnit_of_mul_isUnit_left hu
  have hu₂ := isUnit_of_mul_isUnit_right hu
  have : IsNoetherianRing (R.A'c c) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (algebraMap A R.A' c)) _ inferInstance
  have : IsDomain (R.A'c c) := R.isDomain_A'c c hc
  obtain ⟨Φ, sq, hopen⟩ := exists_isPullback_XB i0 p R.A' (R.A'c c)
  have hsm : SmoothOfRelativeDimension 1 (hB i0 p (R.A'c c)) := H₁ (R.A'c c) hu₁ Φ _ sq
  have sqZ := (IsPullback.of_hasPullback i Φ).paste_vert sq
  have het : Etale (pullback.snd i Φ ≫ hB i0 p (R.A'c c)) := H₂ (R.A'c c) hu₂ _ _ sqZ
  have : IsProper (pullback.snd i Φ ≫ hB i0 p (R.A'c c)) :=
    MorphismProperty.of_isPullback sqZ inferInstance
  have : LocallyQuasiFinite (pullback.snd i Φ ≫ hB i0 p (R.A'c c)) :=
    locallyQuasiFinite_of_etale _
  have hfin : IsFinite (pullback.snd i Φ ≫ hB i0 p (R.A'c c)) :=
    IsFinite.of_isProper_of_locallyQuasiFinite _
  have hrange' : Set.range (pullback.snd i Φ) = (Set.range (toNormB i0 p (R.A'c c)))ᶜ := by
    rw [Scheme.Pullback.range_snd, hrange]
    have : Set.range (toNormB i0 p (R.A'c c)) = Φ.base ⁻¹' Set.range (toNormB i0 p R.A') := by
      simpa [Scheme.Hom.coe_opensRange] using SetLike.ext'_iff.mp hopen
    rw [this, Set.preimage_compl]
  refine ⟨c, mul_ne_zero ha hc0, R.away c hc, ?_⟩
  exact ⟨hsm, pullback i Φ, pullback.snd i Φ, MorphismProperty.pullback_snd _ _ hci, hrange', hfin,
    het⟩

theorem radicialSmoothHyp_of_radicialGenericHyp (hNF : NormalizationFiniteHyp)
    (hRG : RadicialGenericHyp) : RadicialSmoothHyp := by
  intro K _ _ A _ _ _ _ D0 i0 _ _ _ U' p _ _ _
  obtain ⟨a, ha, R, hG⟩ := hRG K A i0 p
  obtain ⟨c, hac, R', hG'⟩ := goodCompactification_of_genericGood hNF i0 p ha R hG
  exact ⟨a * c, hac, R', hG'⟩

end WeilConjectures.TraceFormula.Finiteness


