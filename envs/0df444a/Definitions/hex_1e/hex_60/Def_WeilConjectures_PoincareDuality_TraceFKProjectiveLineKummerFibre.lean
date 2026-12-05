-- Prove2me | Definitions.hex_1e.hex_60.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibre
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:51.380195+00:00
-- url     : https://prove2.me/theorems/1e605b67-33ef-5a93-834b-6731375054fe
-- title:
--   The Kummer class on fibres: setup
-- statement:
--   Preliminaries for the Kummer class of the projective line on fibres.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_72.hex_2b.Def_WeilConjectures_HigherDirectImage_CurveDivMV
import Definitions.hex_4c.hex_7f.Def_WeilConjectures_HigherDirectImage_CurveMVRes
import Definitions.hex_5f.hex_85.Def_WeilConjectures_HigherDirectImage_CurveSecBC
import Definitions.hex_38.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineExcision
import Definitions.hex_12.hex_e1.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass
import Definitions.hex_2e.hex_05.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineInfinityEquation
import Definitions.hex_60.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessDevissageP1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Kummer class on fibres: setup -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine
open WeilConjectures.P1Coherent.P1Open
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.TraceFormula.Finiteness (infι infι_π)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A : Type} [CommRing A] {L : Type} [Field L] [IsAlgClosed L]

set_option backward.isDefEq.respectTransparency.types false in
private theorem opU_eq_secCompl :
    opU A = secCompl (infι A) (isClosed_range_sec (infι_π A)) := by
  apply SetLike.coe_injective
  rw [opU, Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.coe_opensRange]
  exact affineLine_range A

end WeilConjectures.PoincareDuality.TraceFK


