-- Prove2me | Definitions.hex_2b.hex_e8.Def_Kyprianou_Ch10_TiltedTransitionKernel
-- name    : Kyprianou_Ch10_TiltedTransitionKernel
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-07T00:09:53.821626+00:00
-- url     : https://prove2.me/theorems/2be80592-e43c-5602-a415-81ff1cee4d6b
-- title:
--   Size-biased transition kernel of a CSBP
-- statement:
--   The size-biased transition kernel QT of a continuous-state branching process: starting from mass y at time 0, the law of the mass at time t with each outcome m reweighted by the factor m/y. At y = 0 the kernel is the point mass at 0 and at y = infinity the point mass at infinity, by absorbing convention.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.3 part (ii); size-biased transition kernel QT as specified in the part-(ii) repair verdict.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch10

/-- Size-biased transition kernel of a CSBP at horizon `t`.
For finite nonzero starting mass `y`, the mass `m` at time `t` is
weighted by `m / y` under the original transition law
`extendedTransition Y t y`; the kernel is the `QT` of Exercise 10.3
part (ii). At the boundary states the kernel is absorbing by
convention: `QT t 0 = dirac 0` and `QT t ⊤ = dirac ⊤`. -/
noncomputable def tiltedTransition {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (t : Time) (y : Mass) (B : Set Mass) : Mass :=
  if y = 0 then (Measure.dirac (0 : Mass)) B
  else if y = ⊤ then (Measure.dirac (⊤ : Mass)) B
  else ∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂ extendedTransition Y t y

end Kyprianou.Ch10


