-- Prove2me | Definitions.hex_e7.hex_06.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegreeHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegreeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:37.077527+00:00
-- url     : https://prove2.me/theorems/e706e3ab-f3e2-5e63-ad9c-7496fd18c16c
-- title:
--   Pushforward of global divisors
-- statement:
--   `chartDivisorGlobalPush`: the pushforward of divisors on $X$ to divisors on $Y$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_52.hex_7e.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2
import Definitions.hex_d5.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegree

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward of global divisors -/

open private WeilConjectures.PoincareDuality.TraceFK.chartDivisorTerminalIso from Definitions.hex_d5.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegree

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale


namespace WeilConjectures.PoincareDuality.TraceFK
open private chartDivisorTerminalIso from Definitions.hex_d5.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegree

section Degree

variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c] [CompactSpace X]

end Degree

section Push

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)
  [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY]

include hf in

/-- The pushforward of global divisors along `f`. -/
def chartDivisorGlobalPush :
    ToType ((Dq cX).obj.obj (op (termObj X))) →+ ToType ((Dq cY).obj.obj (op (termObj Y))) :=
  ((chartDivisorPush f cX cY hf).hom.app (op (termObj Y))).hom.comp
    ((Dq cX).obj.map (chartDivisorTerminalIso f).hom.op).hom

end Push

end WeilConjectures.PoincareDuality.TraceFK


