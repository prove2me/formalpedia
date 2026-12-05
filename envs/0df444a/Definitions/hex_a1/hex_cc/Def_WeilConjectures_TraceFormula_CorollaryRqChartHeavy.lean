-- Prove2me | Definitions.hex_a1.hex_cc.Def_WeilConjectures_TraceFormula_CorollaryRqChartHeavy
-- name    : WeilConjectures_TraceFormula_CorollaryRqChartHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:45:23.980281+00:00
-- url     : https://prove2.me/theorems/a1cc1cbd-de76-5aa2-a85c-a27c90b4b6dc
-- title:
--   Base change of higher direct images to an étale chart
-- statement:
--   For an étale $g:\operatorname{Spec}A\to T$ and $f:Y\to T$ isomorphic to the projective line over $T$, `chartBC q F`: $g^*R^qf_*F\cong R^q\pi_*(F|_{\mathbb P^1_A})$, with $\pi:\mathbb P^1_A\to\operatorname{Spec}A$ (base change of higher direct images along étale maps).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_dc.Def_WeilConjectures_Etale_BaseChangeEtaleHeavy
import Definitions.hex_65.hex_42.Def_WeilConjectures_TraceFormula_CorollaryRqChart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of higher direct images to an étale chart -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Rq

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

section Square

variable {A : Type} [CommRing A] {T : Scheme.{0}} (g : Spec (.of A) ⟶ T)

variable {Y : Scheme.{0}} {f : Y ⟶ T} (e : Y ≅ P1W T) (he : e.hom ≫ P1W.π T = f)

variable [Etale g]

include he in

/-- `g^* R^q f_* F ≅ R^q π_* (F restricted to ℙ¹_A)` for an étale chart `g`. -/
def chartBC (q : ℕ) (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback g).obj ((higherDirectImage f q).obj F) ≅
      (higherDirectImage (P1.π A) q).obj ((smallEtalePullback (chartLift g ≫ e.inv)).obj F) :=
  have := quasiCompact_of_iso e he
  have := quasiSeparated_of_iso e he
  asIso (higherDirectImageBaseChange (isPullback_chart' g e he) q F)

end Square

end WeilConjectures.TraceFormula.Rq


