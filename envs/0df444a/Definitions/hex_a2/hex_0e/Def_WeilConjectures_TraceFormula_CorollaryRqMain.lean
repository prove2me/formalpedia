-- Prove2me | Definitions.hex_a2.hex_0e.Def_WeilConjectures_TraceFormula_CorollaryRqMain
-- name    : WeilConjectures_TraceFormula_CorollaryRqMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:44:43.922541+00:00
-- url     : https://prove2.me/theorems/a20e707d-987c-5551-a1bf-1f305ed05828
-- title:
--   An integer invertible in the base field is invertible on charts
-- statement:
--   If $n\ne0$ in the field $K$ and $T$ is a $K$-scheme, then $n$ is a unit in $\Gamma(T,U)$ for every affine open $U$ (`isUnit_chart`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8e.hex_47.Def_WeilConjectures_TraceFormula_AdditivityCompactSheaf
import Definitions.hex_65.hex_42.Def_WeilConjectures_TraceFormula_CorollaryRqChart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An integer invertible in the base field is invertible on charts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Rq

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj
open WeilConjectures.TraceFormula.Finiteness WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false

section General

variable (K : Type) [Field K] [PerfectField K] {T : Scheme.{0}} (t : T ⟶ Spec (.of K))
  [LocallyOfFiniteType t] {Y : Scheme.{0}} {f : Y ⟶ T} (e : Y ≅ P1W T)
  (he : e.hom ≫ P1W.π T = f) {F : SmallEtaleAbelianSheaf Y} (hF : IsConstructibleTorsion F)
  (n : ℕ) (hn : (n : K) ≠ 0) (hnF : n • 𝟙 F = 0)

omit [PerfectField K] [LocallyOfFiniteType t] in
include t hn in

lemma isUnit_chart (U : T.affineOpens) : IsUnit (n : Γ(T, U.1)) := by
  have := (Ne.isUnit hn).map (chartHom t U)
  rwa [map_natCast] at this

end General

open ModEll

end WeilConjectures.TraceFormula.Rq


