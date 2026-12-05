-- Prove2me | Definitions.hex_f0.hex_bd.Def_WeilConjectures_CurveTrace_PerfectConstructibleOpen
-- name    : WeilConjectures_CurveTrace_PerfectConstructibleOpen
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:17.616544+00:00
-- url     : https://prove2.me/theorems/f0bdcc07-a235-56df-85fa-bdeff43ccd5c
-- title:
--   Finite local constancy on an open transfers to its image
-- statement:
--   If $j^{*}F$ is finite locally constant for an open immersion $j$, so is the restriction of $F$ to the open image of $j$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_18.hex_ac.Def_WeilConjectures_CurveTrace_PerfectFiniteSupport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite local constancy on an open transfers to its image -/

noncomputable section
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

theorem lcc_opensRange_of_lcc_pullback {Y X : Scheme.{0}} (j : Y ⟶ X)
    [IsOpenImmersion j] {F : SmallEtaleAbelianSheaf X}
    (hj : IsFiniteLocallyConstant ((smallEtalePullback j).obj F)) :
    IsFiniteLocallyConstant ((smallEtalePullback j.opensRange.ι).obj F) := by
  let e := j.isoOpensRange
  have he : e.hom ≫ j.opensRange.ι = j := Scheme.Hom.isoOpensRange_hom_ι j
  exact isFiniteLocallyConstant_pullback_of_fac e.inv j
    (by calc
      e.inv ≫ j = e.inv ≫ (e.hom ≫ j.opensRange.ι) := congrArg (fun g => e.inv ≫ g) he.symm
      _ = j.opensRange.ι := by simp) hj

end WeilConjectures.CurveTrace


