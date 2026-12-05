-- Prove2me | Definitions.hex_fc.hex_e4.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:25:26.793878+00:00
-- url     : https://prove2.me/theorems/fce4584d-bf24-594c-88f0-704f1a365786
-- title:
--   Local constancy after base change to an elementary fibration
-- statement:
--   For $n$ invertible in $A$, the higher direct images along $\mathbb P^1_{A'}\to\operatorname{Spec}A'$ of the pulled-back $j_!p_*(\mathbb Z/n)$ are finite locally constant (`E.lcc_higherDirectImage_bc`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b0.hex_46.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy1
import Definitions.hex_4e.hex_34.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLerayHeavy
import Definitions.hex_58.hex_40.Def_WeilConjectures_TraceFormula_FinitenessNormalHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local constancy after base change to an elementary fibration -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

section Over

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {D0 : Scheme.{0}}
  {i0 : D0 ⟶ P1 A} [IsClosedImmersion i0] {U' : Scheme.{0}}
  {p : U' ⟶ (openCompl i0).toScheme} [IsFinite p] [AlgebraicGeometry.Etale p]
  (E : ElemFibOfFiniteEtale K A i0 p) (M : Ab.{1})

variable [PerfectField K] [IsDomain A] [Algebra.FiniteType K A]

theorem ElemFibOfFiniteEtale.lcc_higherDirectImage_bc (n : ℕ) [NeZero n] (hn : IsUnit (n : A))
    (q : ℕ) :
    IsFiniteLocallyConstant ((higherDirectImage (P1.π E.rad.A') q).obj
      ((smallEtalePullback (P1.bcMap A E.rad.A')).obj
        ((shriek (jCompl i0)).obj ((smallEtalePushforward p).obj (const U' (TorsionColim.zmodAb.{0} n)))))) := by
  let N := (shriek (jCompl E.i)).obj (const _ (TorsionColim.zmodAb.{0} n))
  have h1 : IsFiniteLocallyConstant ((smallEtalePushforward E.g).obj
      ((higherDirectImage E.D.f q).obj N)) :=
    isFiniteLocallyConstant_pushforward_finiteEtale E.g (ElemFibOfFiniteEtale.isFiniteLocallyConstant_shriek i0 p E n hn q)
  have e : (higherDirectImage (P1.π E.rad.A') q).obj
      ((smallEtalePullback (P1.bcMap A E.rad.A')).obj
        ((shriek (jCompl i0)).obj ((smallEtalePushforward p).obj (const U' (TorsionColim.zmodAb.{0} n))))) ≅
      (smallEtalePushforward E.g).obj ((higherDirectImage E.D.f q).obj N) :=
    (higherDirectImage (P1.π E.rad.A') q).mapIso (E.bcIsoPush _) ≪≫
      higherDirectImagePushforwardIso E.F (P1.π E.rad.A') N q ≪≫
        eqToIso (by rw [E.F_π]) ≪≫ higherDirectImageCompIso E.D.f E.g N q
  exact (isFiniteLocallyConstant_iso e).mpr h1

end Over

end WeilConjectures.TraceFormula.Finiteness


