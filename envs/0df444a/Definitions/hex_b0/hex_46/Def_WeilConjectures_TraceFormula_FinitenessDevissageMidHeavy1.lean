-- Prove2me | Definitions.hex_b0.hex_46.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:06.105685+00:00
-- url     : https://prove2.me/theorems/b04629e8-a27a-5300-a49e-6e668ddb0c3f
-- title:
--   Base change of a pushed-forward extension by zero
-- statement:
--   `E.bcIsoPush`: the pullback to $\mathbb P^1_{A'}$ of $j_!p_*\underline M$ is $F_*$ of the extension by zero of $\underline M$ on the elementary fibration.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_15.hex_16.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy2
import Definitions.hex_79.hex_eb.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidPushHeavy
import Definitions.hex_e0.hex_90.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy2
import Definitions.hex_cc.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessDevissageMid

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of a pushed-forward extension by zero -/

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

/-- Pullback to `ℙ¹_{A'}` of `j_! p_* M` as the pushforward along `E.F` of an extension by zero. -/
def ElemFibOfFiniteEtale.bcIsoPush :
    (smallEtalePullback (P1.bcMap A E.rad.A')).obj
        ((shriek (jCompl i0)).obj ((smallEtalePushforward p).obj (const U' M))) ≅
      (smallEtalePushforward E.F).obj ((shriek (jCompl E.i)).obj (const _ M)) := by
  let bc := P1.bcMap A E.rad.A'
  let fst := pullback.fst (jCompl i0) bc
  let q := pullback.fst p fst
  let fst' := pullback.fst (jB i0 E.rad.A') E.F
  let snd' := pullback.snd (jB i0 E.rad.A') E.F

  have e1 := (shriekBaseChangeIso (jCompl i0) bc).app ((smallEtalePushforward p).obj (const U' M))
  have e2 := (bcIso (IsPullback.of_hasPullback p fst)).app (const U' M)
  have e3 := (smallEtalePullbackConstantIso q).app M

  have e4 : (smallEtalePushforward (pB i0 p E.rad.A')).obj (const _ M) ≅
      (smallEtalePushforward fst').obj (const _ M) :=
    (pushforwardEqIso E.ψ_fst.symm).app _ ≪≫ ((smallEtalePushforwardComp E.ψ.hom fst').app _).symm ≪≫
      (smallEtalePushforward fst').mapIso (pushforwardIsoPullbackInv E.ψ _ ≪≫
        (smallEtalePullbackConstantIso E.ψ.inv).app M)

  have e5 := shriekPushforwardIso (jB i0 E.rad.A') (pullback.snd i0 bc) (cover_bc i0 bc) E.F
    (const _ M)

  have e6 : (shriek snd').obj (const _ M) ≅ (shriek (jCompl E.i)).obj (const _ M) :=
    (shriek snd').mapIso (((smallEtalePullbackConstantIso E.isPullback.isoPullback.inv).app M).symm ≪≫
        ((shriekIsoPullbackInv E.isPullback.isoPullback).app _).symm) ≪≫
      ((shriekCompIso E.isPullback.isoPullback.hom snd').app _).symm ≪≫
        (shriekEqIso E.φ_snd).app _
  exact e1 ≪≫ (shriek (jB i0 E.rad.A')).mapIso (e2 ≪≫ (smallEtalePushforward _).mapIso e3 ≪≫ e4) ≪≫
    e5 ≪≫ (smallEtalePushforward E.F).mapIso e6

variable [PerfectField K] [IsDomain A] [Algebra.FiniteType K A]

end Over

end WeilConjectures.TraceFormula.Finiteness


