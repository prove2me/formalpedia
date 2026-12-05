-- Prove2me | Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic
-- name    : WeilConjectures_Etale_TraceFlatIntrinsic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:46.339179+00:00
-- url     : https://prove2.me/theorems/0d1746c5-7f13-5ebc-901e-5992d4cf4e6b
-- title:
--   The geometric point of the fibre given by a fibre point
-- statement:
--   For $f:X\to Y$, $s:\operatorname{Spec}K\to Y$ and a fibre point $t$ of $f$ over $s$, `geometricLift f s t` is the point $\operatorname{Spec}K\to X\times_Y\operatorname{Spec}K$ it defines.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_f1.Def_WeilConjectures_Etale_TraceFlatLocalFactor
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The geometric point of the fibre given by a fibre point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)

/-- The point of the geometric fibre defined by a fibre point. -/
def geometricLift (t : FibPt f s) : Spec (.of K) ⟶ pullback s f :=
  pullback.lift (𝟙 _) t.val (by simpa only [Category.id_comp] using t.property.symm)

theorem geometricLift_snd (t : FibPt f s) :
    geometricLift f s t ≫ pullback.snd s f = t.val :=
  pullback.lift_snd _ _ _

variable [IsFinite f] [IsAlgClosed K]

end WeilConjectures.Etale.TraceFlat


