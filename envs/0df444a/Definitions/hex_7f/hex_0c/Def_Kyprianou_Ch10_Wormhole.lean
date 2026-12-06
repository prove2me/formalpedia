-- Prove2me | Definitions.hex_7f.hex_0c.Def_Kyprianou_Ch10_Wormhole
-- name    : Kyprianou_Ch10_Wormhole
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-06T06:47:06.130067+00:00
-- url     : https://prove2.me/theorems/7f0c0abf-f061-51cb-892e-08aa42502714
-- title:
--   Kyprianou_Ch10_Wormhole (minimal mechanism and h-transform probe)
-- statement:
--   Round four wormhole definition layer: the minimal branching mechanism with an explicit drift kappa, the Cramer h-transform of a mechanism, and the three mechanical child obligations of the weakened Grey twin.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle

set_option autoImplicit false
open scoped NNReal ENNReal

namespace Kyprianou.Ch10.Wormhole

/-- The minimal branching mechanism with an explicit drift kappa: no killing,
no Gaussian part and no jump measure, so the mechanism is exactly the linear
function psi (theta) = -kappa * theta.  It is the smallest mechanism with a
prescribed slope, and it is the probe case for the Cramer h-transform. -/
def minimalMechanismPsi (kappa : ℝ≥0) : Kyprianou.Ch10.Mechanism :=
  fun theta => -(kappa : ℝ) * (theta : ℝ)

/-- The Cramer h-transform of a mechanism at the positive shift h: the
transformed mechanism is psi (theta + h) - psi h. -/
def hTransformMechanism (psi : Kyprianou.Ch10.Mechanism) (h : ℝ≥0) :
    Kyprianou.Ch10.Mechanism :=
  fun theta => psi (theta + h) - psi h

/-- First mechanical child of the weakened Grey twin: a vanishing killing rate
forces the mechanism to vanish at the origin. -/
def greyChildKilling (T : Kyprianou.Ch10.Mechanism.Parameters) : Prop :=
  T.killing = 0 → Kyprianou.Ch10.Mechanism.psi T 0 = 0

/-- Second mechanical child: a vanishing mechanism at the origin makes the Grey
reciprocal integrand infinite at the origin. -/
def greyChildReciprocal (T : Kyprianou.Ch10.Mechanism.Parameters) : Prop :=
  Kyprianou.Ch10.Mechanism.psi T 0 = 0 →
    Kyprianou.Ch10.reciprocalAbsMechanism T 0 = ⊤

/-- Third child: the Grey criterion needs the reciprocal integrand to be
infinite on a set of positive measure near the origin, not at the single point
zero.  This child is the analysis bridge and it is the one that fails. -/
def greyChildDivergence (T : Kyprianou.Ch10.Mechanism.Parameters) : Prop :=
  Kyprianou.Ch10.reciprocalAbsMechanism T 0 = ⊤ →
    Kyprianou.Ch10.GreyNearZeroDivergence T

end Kyprianou.Ch10.Wormhole


