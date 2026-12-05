-- Prove2me | Definitions.hex_9f.hex_e7.Def_WeilConjectures_CurveTrace_PerfectFiniteHomSheafExact
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomSheafExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:16.11856+00:00
-- url     : https://prove2.me/theorems/9fe7e770-f1b2-5488-ba78-d2f4b0559bb0
-- title:
--   Equivariant homomorphisms preserve short exact sequences with injective stalks
-- statement:
--   For a short exact sequence of sheaves with $G$-action killed by $n$ whose first term has injective $\mathbb Z/n[G]$-modules as stalks, applying equivariant homomorphisms from $(M,\sigma)$ gives a short exact sequence (`sheaf_shortExact`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ad.hex_4d.Def_WeilConjectures_CurveTrace_PerfectCanonicalExactReflection
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_28.hex_d7.Def_WeilConjectures_CurveTrace_PerfectFiniteHomExact
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Equivariant homomorphisms preserve short exact sequences with injective stalks -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {G M : Type} [Monoid G] [Finite G]
  [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)
  (n : ℕ) (S : ShortComplex (Action (SmallEtaleAbelianSheaf X) G))
  (h₁ : n • 𝟙 S.X₁.V = 0) (h₂ : n • 𝟙 S.X₂.V = 0) (h₃ : n • 𝟙 S.X₃.V = 0)

include h₁ h₂ h₃ in
theorem sheaf_shortExact
    (hS : (S.map (Action.forget (SmallEtaleAbelianSheaf X) G)).ShortExact)
    (hi : ∀ x : X, Injective (TorsionActions.throughModule (sf (Godement.point X x))
      n S.X₁.V h₁ S.X₁.ρ)) :
    (S.map (functor σ)).ShortExact := by
  apply Godement.shortExact_of_canonical_fibres X
  intro x
  let Φ := sf (Godement.point X x)
  let Sx := S.map (Φ.mapAction G)
  have hx : (Sx.map (Action.forget Ab.{1} G)).ShortExact := by
    let : Mono (S.map (Action.forget (SmallEtaleAbelianSheaf X) G)).f := hS.mono_f
    let : Epi (S.map (Action.forget (SmallEtaleAbelianSheaf X) G)).g := hS.epi_g
    exact hS.map Φ
  have hh := shortExact_of_injective_first n G Sx
    (TorsionActions.throughKilled Φ n S.X₁.V h₁)
    (TorsionActions.throughKilled Φ n S.X₂.V h₂)
    (TorsionActions.throughKilled Φ n S.X₃.V h₃) σ hx (hi x)
  let e : ((S.map (functor σ)).map Φ) ≅ (Sx.map (functor σ)) :=
    ShortComplex.isoMk (comparisonIso σ Φ S.X₁) (comparisonIso σ Φ S.X₂)
      (comparisonIso σ Φ S.X₃)
      (comparison_naturality σ Φ S.f).symm (comparison_naturality σ Φ S.g).symm
  exact ShortComplex.shortExact_of_iso e.symm hh

end WeilConjectures.CurveTrace.FiniteHom


