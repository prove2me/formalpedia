-- Prove2me | Definitions.hex_2c.hex_40.Def_BrownianMotion_Auxiliary_StoppedValue_F000
-- name    : BrownianMotion_Auxiliary_StoppedValue_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:14.01462+00:00
-- url     : https://prove2.me/theorems/2c4057cb-ac5c-5fd6-bcc3-52fc830d46ce
-- title:
--   BrownianMotion definitions: Stopped Value
-- statement:
--   This module preserves the definitions and supporting declarations in the Stopped Value development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedValue.lean#L47-L55

import Definitions.hex_54.hex_a8.Def_BrownianMotion_Auxiliary_StronglyMeasurablePath_F000
import Definitions.hex_ce.hex_1d.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F001
import Definitions.hex_e6.hex_d3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F002
import Definitions.hex_9f.hex_a1.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F004
import Mathlib.Probability.Process.Stopping

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Stopped value of a stochastic process

In mathlib, given a stochastic process `X : ι → Ω → E` and `τ : Ω → WithTop ι` a stopping time,
we define `stoppedValue X τ ω` as `X (τ ω)` if `τ ω ≠ ⊤`, and an arbitrary value otherwise.
This is not well suited in a number of context where `X` converges almost surely at infinity,
and we would expect the stopped value to be equal to the limit random variable when `τ ω = ⊤`
(this is for example true if `X` is a uniformly integrable martingale).

This limit process is always defined in mathlib as `𝓕.limitProcess X P`, with a default value
when it does not make sense. In this file we define `𝓕.stoppedValue' X τ P ω` to be equal
to `X (τ ω)` if `τ ω ≠ ⊤`, and `𝓕.limitProcess X P ω` otherwise.

-/

public section

open MeasureTheory

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} {t : ι}

namespace Filtration

section Def

/-! ### Definition of the stopped value -/

variable [TopologicalSpace E] [Zero E] [Preorder ι] {𝓕 : Filtration ι mΩ}

open scoped Classical in
/-- Given a stochastic process `X` and a stopping time `τ` `𝓕.stoppedValue' X τ P` is the process
given by `X (τ ω)`, where `X ⊤` is given by `𝓕.limitProcess X P`. -/
noncomputable def stoppedValue' (X : ι → Ω → E) (τ : Ω → WithTop ι)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) (ω : Ω) : E :=
  if h : τ ω = ⊤
    then 𝓕.limitProcess X P ω
    else
      X ((τ ω).untop h) ω
end Def

end Filtration

section Measurability

/-! ### Strong measurability of the stopped value with respect to the stopped sigma-algebra -/

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {𝓕 : Filtration ι mΩ} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]

variable [MeasurableSpace ι] [BorelSpace ι]

end Measurability

end MeasureTheory


