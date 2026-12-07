-- Prove2me | Definitions.hex_ce.hex_45.Def_Kyprianou_Ch10_SizeBiasedTransition
-- name    : Kyprianou_Ch10_SizeBiasedTransition
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-07T00:16:23.257484+00:00
-- url     : https://prove2.me/theorems/ce452476-01f2-5d17-a5aa-6d9247d8e6ad
-- title:
--   Size-biased transition kernel for continuous-state branching processes
-- statement:
--   The size-biased transition kernel of a continuous-state branching process. From mass $y$, the next mass $m$ is weighted by the factor $m/y$ against the extended transition law, so that for finite $y > 0$ the kernel is the $m/y$-weighted restriction of the extended transition law to the target set. At $y = 0$ the kernel is the Dirac mass at $0$ (a population started from $0$ stays at $0$), and at $y = \top$ it is the Dirac mass at $\top$ (the absorbing infinite state). For a critical branching mechanism the total mass of this kernel is $1$ at every finite positive $y$, and its mass on any fixed compact set vanishes uniformly over $y \ge \delta > 0$ as time tends to infinity; this is the uniform-escape ingredient in the proof of Exercise 10.3(ii) in Kyprianou (2006).
--
--   **Formalization Note** Lean writes the mass space as $\mathbb{R}_{\ge 0}^{\infty}$ and the kernel as a function returning an extended nonnegative real for each target set.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.3, part ii (original physical PDF pages [300, 301]; Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf); size-biased kernel as specified in the part-ii repair verdict (Missing Lemma 2).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch10

/-- The size-biased transition kernel of a continuous-state branching process:
from mass `y`, the next mass `m` is weighted by the factor `m / y` against the
extended transition law. At `y = 0` the kernel is the Dirac mass at `0`
(the process started from `0` stays at `0`); at `y = ⊤` it is the Dirac mass
at `⊤` (the absorbing infinite state). For finite `y > 0` it is the
`m / y`-weighted restriction of `extendedTransition Y t y`. -/
noncomputable def sizeBiasedTransition {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (t : Time) (y : Mass) (B : Set Mass) : Mass :=
  if y = 0 then Measure.dirac (0 : Mass) B
  else if y = ⊤ then Measure.dirac (⊤ : Mass) B
  else ∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂ extendedTransition Y t y

end Kyprianou.Ch10


