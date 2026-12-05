-- Prove2me | Definitions.hex_71.hex_c4.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrinkHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessSteinGenShrinkHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:47:21.371433+00:00
-- url     : https://prove2.me/theorems/71c47be1-1406-5501-9db4-a9059f96040c
-- title:
--   Good compactifications survive localization
-- statement:
--   Under `NormalizationFiniteHyp`, a good compactification over `R.A'` stays good over `R.A'c c` (`goodCompactification_away`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7e.hex_86.Def_WeilConjectures_TraceFormula_FinitenessNormalRadBCHeavy
import Definitions.hex_77.hex_67.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrink

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Good compactifications survive localization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section Shrink

variable {K : Type} [Field K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]

omit [IsDomain A] in
attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange in

theorem goodCompactification_away (hNF : NormalizationFiniteHyp) [Etale p]
    [Algebra.FiniteType K A] {a : A} (R : RadicialData K A a) [IsNoetherianRing R.A'] (c : A)
    (hc : algebraMap A R.A' c ≠ 0) (hG : GoodCompactification i0 p R.A') :
    GoodCompactification i0 p (R.A'c c) := by
  have : IsReduced (U'B i0 p R.A') := isReduced_U'B i0 p R.A'
  have : IsFinite (πB i0 p R.A') := hNF K R.A' (pB i0 p R.A' ≫ jB i0 R.A')
  have : IsNoetherianRing (R.A'c c) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (algebraMap A R.A' c)) _ inferInstance
  have : IsDomain (R.A'c c) := R.isDomain_A'c c hc
  obtain ⟨hsm, Z, i, hci, hrange, hfin, het⟩ := hG
  obtain ⟨Φ, sq, hopen⟩ := exists_isPullback_XB i0 p R.A' (R.A'c c)
  have hsm' : SmoothOfRelativeDimension 1 (hB i0 p (R.A'c c)) :=
    MorphismProperty.of_isPullback sq hsm
  have sqZ := (IsPullback.of_hasPullback i Φ).paste_vert sq
  have hfin' : IsFinite (pullback.snd i Φ ≫ hB i0 p (R.A'c c)) := MorphismProperty.of_isPullback sqZ hfin
  have het' : Etale (pullback.snd i Φ ≫ hB i0 p (R.A'c c)) := MorphismProperty.of_isPullback sqZ het
  have hrange' : Set.range (pullback.snd i Φ) = (Set.range (toNormB i0 p (R.A'c c)))ᶜ := by
    rw [Scheme.Pullback.range_snd, hrange]
    have : Set.range (toNormB i0 p (R.A'c c)) = Φ.base ⁻¹' Set.range (toNormB i0 p R.A') := by
      simpa [Scheme.Hom.coe_opensRange] using SetLike.ext'_iff.mp hopen
    rw [this, Set.preimage_compl]
  exact ⟨hsm', pullback i Φ, pullback.snd i Φ, MorphismProperty.pullback_snd _ _ hci, hrange',
    hfin', het'⟩

end Shrink

end WeilConjectures.TraceFormula.Finiteness


