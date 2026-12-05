-- Prove2me | Definitions.hex_f5.hex_00.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterExchange
-- name    : WeilConjectures_PoincareDuality_TraceFKChartParameterExchange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:20.343969+00:00
-- url     : https://prove2.me/theorems/f500e7f7-eea6-5f8e-b39f-210c266fb5eb
-- title:
--   Elementary exchanges of regular sequences
-- statement:
--   For a module $M$ over a ring $R$, `RegularParameterStep M` relates two finite sequences that differ in one entry, both being $M$-regular; its reflexive-transitive closure is used to exchange regular parameters one at a time.
-- source:
--   SGA 4, Exp. XVIII, 2.5; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.IsSMulRegular

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Elementary exchanges of regular sequences -/

open Relation RingTheory.Sequence Submodule IsLocalRing

namespace WeilConjectures.PoincareDuality.TraceFK

universe u

variable {R : Type u} [CommRing R]

inductive RegularParameterStep (M : Type u) [AddCommGroup M] [Module R M] :
    List R → List R → Prop
  | replace (before after : List R) (a b : R)
      (ha : IsRegular M (before ++ a :: after))
      (hb : IsRegular M (before ++ b :: after)) :
      RegularParameterStep M (before ++ a :: after) (before ++ b :: after)

private def insertSecond (x : R) : List R → List R
  | [] => [x]
  | a :: as => a :: x :: as

end WeilConjectures.PoincareDuality.TraceFK


