-- Prove2me | Definitions.hex_7e.hex_2e.Def_WeilConjectures_PoincareDuality_TraceFKChartNormAffineFibre
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormAffineFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:55:10.503949+00:00
-- url     : https://prove2.me/theorems/7e2e8cb9-2896-50c8-91f7-14614283f644
-- title:
--   The ring map of a fibre
-- statement:
--   `chartFibreRingMap`: the map from the field $K$ to the functions on the fibre of $f$ over $s$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Definitions.hex_1f.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormAffine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The ring map of a fibre -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The map from `K` to the functions on the fibre over `s`. -/
abbrev chartFibreRingMap {X Y : Scheme.{0}} (f : X ⟶ Y) {K : Type} [Field K]
    (s : Spec (.of K) ⟶ Y) : CommRingCat.of K ⟶ Γ(pullback s f, ⊤) :=
  (Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.fst s f).appTop

end WeilConjectures.PoincareDuality.TraceFK


