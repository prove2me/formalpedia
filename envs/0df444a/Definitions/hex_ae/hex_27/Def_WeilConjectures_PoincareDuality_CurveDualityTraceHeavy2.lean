-- Prove2me | Definitions.hex_ae.hex_27.Def_WeilConjectures_PoincareDuality_CurveDualityTraceHeavy2
-- name    : WeilConjectures_PoincareDuality_CurveDualityTraceHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:55:47.507006+00:00
-- url     : https://prove2.me/theorems/ae270471-26f2-56a1-a6b0-5394fdc73948
-- title:
--   The trace map of constant sheaves along a finite map
-- statement:
--   `epsM M`: the trace $f_*M\to M$ of constant sheaves along the finite étale preimage of $U$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_d6.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy2
import Definitions.hex_c2.hex_c8.Def_WeilConjectures_PoincareDuality_CurveDualityTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace map of constant sheaves along a finite map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

/-- The trace map `f_* M ⟶ M` of constant sheaves. -/
def epsM (M : Ab.{1}) : (smallEtalePushforward (pullback.fst (jCompl i) f)).obj
    (const (pullback (jCompl i) f) M) ⟶ const (openCompl i).toScheme M :=
  (smallEtalePushforward (pullback.fst (jCompl i) f)).map (kap i f M).inv ≫
    (pushAdj (pullback.fst (jCompl i) f) (ShriekFin.shriekIsoPushforward _)).counit.app _

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end C2

end WeilConjectures.PoincareDuality.TrC2


