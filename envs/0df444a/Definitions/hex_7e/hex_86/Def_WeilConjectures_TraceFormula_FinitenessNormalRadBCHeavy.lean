-- Prove2me | Definitions.hex_7e.hex_86.Def_WeilConjectures_TraceFormula_FinitenessNormalRadBCHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessNormalRadBCHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:38:12.700248+00:00
-- url     : https://prove2.me/theorems/7e86631a-af3e-54b7-888f-3f1060156b52
-- title:
--   Normalization commutes with open base change
-- statement:
--   For an open immersion $\operatorname{Spec}B'\to\operatorname{Spec}B$, `XB` over $B'$ is the pullback of `XB` over $B$, compatibly with the open inclusions of the covers (`exists_isPullback_XB`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ec.hex_5c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isPullback_normalization
import Definitions.hex_20.hex_6a.Def_WeilConjectures_TraceFormula_FinitenessNormalRadBC

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Normalization commutes with open base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

universe u

section NormalizationIso

variable {X X' Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  (f' : X' ⟶ Y) [QuasiCompact f'] [QuasiSeparated f'] (e : X' ≅ X) (H : f' = e.hom ≫ f)

end NormalizationIso

attribute [local instance] ULift.algebra'

section BaseChange

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme)
  (B : Type) [CommRing B] [Algebra A B] (B' : Type) [CommRing B'] [Algebra A B'] [Algebra B B']
  [IsScalarTower A B B']

variable [IsFinite p] [IsNoetherianRing B] [IsNoetherianRing B']
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B')))]

theorem exists_isPullback_XB : ∃ Φ : XB i0 p B' ⟶ XB i0 p B,
    IsPullback Φ (hB i0 p B') (hB i0 p B) (Spec.map (CommRingCat.ofHom (algebraMap B B'))) ∧
      (toNormB i0 p B').opensRange = Φ ⁻¹ᵁ (toNormB i0 p B).opensRange := by
  obtain ⟨Ψ, sq, hΨ⟩ := WeilConjectures.TraceFormula.Finiteness.exists_isPullback_normalization (isPullback_u'Map_comp i0 p B B')
  refine ⟨Ψ, sq.paste_vert (P1.isPullback_bcMap B B'), ?_⟩
  rw [opensRange_toNormalization, opensRange_toNormalization, opensRange_jB i0 B B',
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq.w]

end BaseChange

end WeilConjectures.TraceFormula.Finiteness


