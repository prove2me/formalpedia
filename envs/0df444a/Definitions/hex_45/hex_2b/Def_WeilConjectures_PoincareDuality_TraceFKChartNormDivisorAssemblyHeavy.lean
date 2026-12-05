-- Prove2me | Definitions.hex_45.hex_2b.Def_WeilConjectures_PoincareDuality_TraceFKChartNormDivisorAssemblyHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormDivisorAssemblyHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:52.334902+00:00
-- url     : https://prove2.me/theorems/452b4b67-f8ee-5d98-9180-40f507d27773
-- title:
--   The map of divisor sequences
-- statement:
--   Here $f:X\to Y$ is a finite morphism of smooth curves over $k$ with structure maps $c_X$, $c_Y$, and `Dq c` the sheaf of divisors on the $k$-points. If the norm of functions and the pushforward of divisors commute with the divisor map, they give a map of short exact sequences $f_*(0\to\mathbb G_m\to\mathcal K^\times\to\mathrm{Div})\to(\ldots)_Y$ (`chartDivisorSequenceMap`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_d5.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorGlobalDegree
import Definitions.hex_41.hex_ae.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericIncl
import Definitions.hex_52.hex_7e.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map of divisor sequences -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [IsDominant f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
  [IsFinite (Spec.map (chartFunctionFieldMap f))] [Flat (Spec.map (chartFunctionFieldMap f))]

variable [Flat f] [IsLocallyNoetherian Y]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency.types false in

/-- The map of divisor sequences given by the norm and the pushforward of divisors. -/
def chartDivisorSequenceMap
    (h : (smallEtalePushforward f).map (divMap cX) ≫ chartDivisorPush f cX cY hf =
      chartNormGeneric f ≫ divMap cY) :
    (divSeq cX).map (smallEtalePushforward f) ⟶ divSeq cY :=
  ShortComplex.homMk (chartNormGm f) (chartNormGeneric f) (chartDivisorPush f cX cY hf)
    (chartNormGeneric_incl f).symm h.symm

end WeilConjectures.PoincareDuality.TraceFK


