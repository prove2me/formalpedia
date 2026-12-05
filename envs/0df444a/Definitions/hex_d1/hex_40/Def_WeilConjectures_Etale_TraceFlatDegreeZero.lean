-- Prove2me | Definitions.hex_d1.hex_40.Def_WeilConjectures_Etale_TraceFlatDegreeZero
-- name    : WeilConjectures_Etale_TraceFlatDegreeZero
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:30:56.449935+00:00
-- url     : https://prove2.me/theorems/d1407bbb-91d6-5821-b898-864522001884
-- title:
--   Trace data for a finite morphism
-- statement:
--   For $f:X\to Y$ (universe $0$), `FiniteTrace f` consists of a natural transformation $f_*f^{*}\to\mathrm{id}$ on abelian étale sheaves such that, if $f$ has constant rank $\delta$, the composite $F\to f_*f^{*}F\to F$ is multiplication by $\delta$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_8e.hex_1b.Def_WeilConjectures_Etale_TraceFlatNaturality
import Definitions.hex_ea.hex_55.Def_WeilConjectures_Etale_TraceFlatRealization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Trace data for a finite morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale.TraceFlat

/-- A trace `f_* f^* ⟶ id` whose composite with the unit is multiplication by the rank. -/
structure FiniteTrace {X Y : Scheme.{0}} (f : X ⟶ Y) where
  hom : smallEtalePullback f ⋙ smallEtalePushforward f ⟶ 𝟭 _
  rank : ∀ (δ : ℕ), (∀ y : Y, f.finrank y = δ) →
    ∀ F : SmallEtaleAbelianSheaf Y,
      (smallEtalePullbackPushforwardAdjunction f).unit.app F ≫ hom.app F = δ • 𝟙 F

end WeilConjectures.Etale.TraceFlat


