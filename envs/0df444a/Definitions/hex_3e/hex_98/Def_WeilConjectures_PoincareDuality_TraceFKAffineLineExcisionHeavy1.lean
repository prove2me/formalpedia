-- Prove2me | Definitions.hex_3e.hex_98.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineExcisionHeavy1
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineExcisionHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:37.887155+00:00
-- url     : https://prove2.me/theorems/3e98ed12-abfe-5d16-a478-05bfa0b3ed28
-- title:
--   Excision on the projective line: setup
-- statement:
--   Preliminaries for excision of the section at infinity.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_f4.hex_28.Def_WeilConjectures_Coherent_P1Charts
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_24.hex_0d.Def_WeilConjectures_P1Proper_HigherDirectImageExactnessComplement
import Definitions.hex_34.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratClosed
import Definitions.hex_48.hex_de.Def_WeilConjectures_TraceFormula_FinitenessStratCoprod
import Definitions.hex_a2.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratGeneric
import Theorems.hex_84.hex_88.Thm_WeilConjectures_P1Proper_N18_isZero_higherDirectImage_finite
import Definitions.hex_4e.hex_34.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLerayHeavy
import Definitions.hex_38.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineExcision

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Excision on the projective line: setup -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (higherDirectImagePushforwardIso)


namespace WeilConjectures.PoincareDuality.TraceFK

variable (A : Type) [CommRing A]

variable {D P S : Scheme.{0}} (i : D ⟶ P) (p : P ⟶ S) [IsClosedImmersion i]

set_option backward.isDefEq.respectTransparency.types false in
private theorem boundary_higher_zero [IsFinite (i ≫ p)]
    (F : SmallEtaleAbelianSheaf P) (n : ℕ) :
    IsZero ((higherDirectImage p (n + 1)).obj (excisionComplex i F).X₃) :=
  (WeilConjectures.P1Proper.N18.isZero_higherDirectImage_finite (i ≫ p) _ n).of_iso
    (higherDirectImagePushforwardIso i p _ (n + 1))

end WeilConjectures.PoincareDuality.TraceFK


