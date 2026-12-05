-- Prove2me | Definitions.hex_2b.hex_0f.Def_WeilConjectures_PoincareDuality_TraceFKChartNormScalarOne
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormScalarOne
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:51.922329+00:00
-- url     : https://prove2.me/theorems/2b0f1603-f0f7-5a3c-90ac-ba128ad4e605
-- title:
--   The localized module of a ring
-- statement:
--   `chartRingLoc` sends $1$ to $1$ and its inverse is the algebra map.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Definitions.hex_34.hex_fd.Def_WeilConjectures_PoincareDuality_TraceFKChartNormLocalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The localized module of a ring -/

noncomputable section

namespace WeilConjectures.PoincareDuality.TraceFK

variable {R : Type*} [CommRing R]

theorem chartRingLoc_one (P : Submonoid R) :
    chartRingLoc P (1 : LocalizedModule P R) = 1 := by
  have h : (LocalizedModule.mk (1 : R) (1 : P) : LocalizedModule P R) = 1 :=
    (LocalizedModule.numeratorRingHom (R := R) (A := R) (S := P)).map_one
  calc
    chartRingLoc P 1 = chartRingLoc P (LocalizedModule.mk 1 1) :=
      congrArg (chartRingLoc P) h.symm
    _ = IsLocalization.mk' (Localization P) 1 1 := chartRingLoc_mk P 1 1
    _ = 1 := (IsLocalization.mk'_one (Localization P) (1 : R)).trans (map_one _)

theorem chartRingLoc_symm_apply (P : Submonoid R) (x : Localization P) :
    (chartRingLoc P).symm x = algebraMap (Localization P) (LocalizedModule P R) x := by
  apply (chartRingLoc P).injective
  rw [LinearEquiv.apply_symm_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    chartRingLoc_one, smul_eq_mul, mul_one]

end WeilConjectures.PoincareDuality.TraceFK


