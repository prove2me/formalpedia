-- Prove2me | Definitions.hex_58.hex_40.Def_WeilConjectures_TraceFormula_FinitenessNormalHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessNormalHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:22:21.868147+00:00
-- url     : https://prove2.me/theorems/58400d8e-aa46-524f-8c57-f0a13e4ddaba
-- title:
--   Local constancy for the extension by zero on an elementary fibration
-- statement:
--   For an elementary fibration `E` and $n$ invertible in $A$, the higher direct images along `E.D.f` of the extension by zero of $\mathbb Z/n$ from the complement of the divisor are finite locally constant (`ElemFibOfFiniteEtale.isFiniteLocallyConstant_shriek`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_89.Def_WeilConjectures_TraceFormula_FinitenessNormalStein
import Definitions.hex_47.hex_06.Def_WeilConjectures_HigherDirectImage_CurveRqLccMainHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local constancy for the extension by zero on an elementary fibration -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]

omit [IsFinite p] in

theorem ElemFibOfFiniteEtale.isFiniteLocallyConstant_shriek [PerfectField K]
    (E : ElemFibOfFiniteEtale K A i0 p) (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) (q : ℕ) :
    IsFiniteLocallyConstant ((higherDirectImage E.D.f q).obj
      ((shriek (jCompl E.i)).obj (const _ (zmodAb.{0} n)))) := by
  have hn'' : IsUnit (n : E.A'') := by
    have h1 := (hn.map (algebraMap A E.rad.A')).map (algebraMap E.rad.A' E.A'')
    simpa using h1
  exact HigherDirectImage.Curve.isFiniteLocallyConstant_shriek_zmod E.D K n hn'' E.i q

end WeilConjectures.TraceFormula.Finiteness


