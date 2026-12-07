-- Prove2me | Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
-- name    : Kyprianou_Ch10_Wormhole_R5
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-06T09:00:38.90312+00:00
-- url     : https://prove2.me/theorems/491a6508-d599-50cd-846c-51175fc3929b
-- title:
--   Kyprianou_Ch10_Wormhole_R5 (jump-free mechanisms, Abelian leg and sibling asymmetry)
-- statement:
--   Round five wormhole definition layer: the jump-free killing, drift and Gaussian mechanisms used to decide the published Grey criterion by hand, and the Laplace transform of the pure killing time used by the Abelian leg.
-- source:
--   Kyprianou (2006), Chapter 10; round 5 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle

set_option autoImplicit false
open scoped NNReal ENNReal

namespace Kyprianou.Ch10.Wormhole.R5

/-- The jump-free mechanism with an explicit killing rate, drift and Gaussian
variance and no jump measure at all.  This is the subfamily on which the
published Grey criterion can be decided by hand. -/
def jumpFreeMechanism (q : ℝ≥0) (d : ℝ) (v : ℝ≥0) :
    Kyprianou.Ch10.Mechanism.Parameters where
  killing := q
  drift := d
  gaussianVariance := v
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by
    rw [MeasureTheory.lintegral_zero_measure]
    simp

/-- The jump-free killing-only mechanism: no drift, no Gaussian part and no
jump measure, so the mechanism is the constant -(q). -/
def pureKillingMechanism (q : ℝ≥0) : Kyprianou.Ch10.Mechanism.Parameters :=
  jumpFreeMechanism q 0 0

/-- The jump-free drift-only mechanism: no killing, no Gaussian part and no
jump measure, so the mechanism is the linear function -(d * theta). -/
def driftOnlyMechanism (d : ℝ) : Kyprianou.Ch10.Mechanism.Parameters :=
  jumpFreeMechanism 0 d 0

/-- The Laplace exponent of the pure killing time at rate q started from x. -/
def killingLaplaceExponent (q x : ℝ) : ℝ :=
  q * x

/-- The Laplace transform of the pure killing time at rate q started from x.
This is the Abelian leg of the q-down-to-zero argument: at rate zero the
transform is one, and it is strictly decreasing in the rate. -/
noncomputable def killingLaplaceTransform (q x : ℝ) : ℝ :=
  Real.exp (-(killingLaplaceExponent q x))

end Kyprianou.Ch10.Wormhole.R5


