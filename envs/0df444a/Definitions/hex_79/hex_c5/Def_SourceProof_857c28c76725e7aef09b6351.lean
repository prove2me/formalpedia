-- Prove2me | Definitions.hex_79.hex_c5.Def_SourceProof_857c28c76725e7aef09b6351
-- name    : SourceProof_857c28c76725e7aef09b6351
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:14:41.67599+00:00
-- url     : https://prove2.me/theorems/79c5387d-33c3-444c-85c5-3f3309ce94b1
-- title:
--   Source proof: neg
-- statement:
--   This module preserves the source proof of neg in the Stopped Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedProcess.lean#L129-L130

import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Stopping


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Nonempty ι]
  {τ : Ω → WithTop ι} {ω : Ω} {t : ι} {X Y : ι → Ω → E}

section stoppedProcess

variable [LinearOrder ι]

section Topology

variable [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]

end Topology

end stoppedProcess

namespace stoppedValue

@[simp] theorem _root_.Prove2MeSourceProof.h_857c28c76725e7aef09b6351 [Neg E] {u : ι → Ω → E} {τ : Ω → WithTop ι} :
    stoppedValue (-u) τ = -stoppedValue u τ := rfl
end stoppedValue

end MeasureTheory


