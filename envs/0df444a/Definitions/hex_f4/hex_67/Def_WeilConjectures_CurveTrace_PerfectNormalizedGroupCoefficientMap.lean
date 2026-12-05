-- Prove2me | Definitions.hex_f4.hex_67.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap
-- name    : WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:35.826426+00:00
-- url     : https://prove2.me/theorems/f467c56a-241e-5b3e-b928-55ada1661161
-- title:
--   Equivariant coefficient maps between group complexes
-- statement:
--   For an equivariant $a:F\to H$ between sheaves killed by $n$ with $G$-actions: `groupNatCoefficientMap`, `groupCoefficientMap`: the induced maps of group complexes of $\mathbb Z/n[G]$-modules.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_a4.Def_WeilConjectures_CurveTrace_PerfectLiftActionComplexMap
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Equivariant coefficient maps between group complexes -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {F H : SmallEtaleAbelianSheaf X} (n : ℕ)
  (hF : n • 𝟙 F = 0) (hH : n • 𝟙 H = 0)
  {G : Type} [Monoid G] (ρ : G →* End F) (σ : G →* End H)
  (a : F ⟶ H) (ha : ∀ g, a ≫ σ g = ρ g ≫ a)

/-- The map of `ℕ`-indexed group complexes induced by an equivariant map. -/
def groupNatCoefficientMap : groupComplexNat X F n hF ρ ⟶ groupComplexNat X H n hH σ :=
  TorsionActions.liftComplexMap n (natTermKilled X F n hF) (natTermKilled X H n hH)
    (natAction X F ρ) (natAction X H σ) ((natSectionsFunctor X).map a) (fun g => by
      change (natSectionsFunctor X).map a ≫ (natSectionsFunctor X).map (σ g) =
        (natSectionsFunctor X).map (ρ g) ≫ (natSectionsFunctor X).map a
      rw [← Functor.map_comp, ← Functor.map_comp, ha g])

/-- The map of group complexes induced by an equivariant map. -/
def groupCoefficientMap : groupComplex X F n hF ρ ⟶ groupComplex X H n hH σ :=
  extendMap (groupNatCoefficientMap n hF hH ρ σ a ha) ComplexShape.embeddingUpNat

end WeilConjectures.CurveTrace.Godement.Normalized


