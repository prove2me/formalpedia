-- Prove2me | Definitions.hex_93.hex_3c.Def_SourceProof_8bcd6e5fb489448c2a33ae53
-- name    : SourceProof_8bcd6e5fb489448c2a33ae53
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:56:20.788535+00:00
-- url     : https://prove2.me/theorems/933ca88f-8440-542e-883c-f23cfe174fd7
-- title:
--   Source proof: sub
-- statement:
--   This module preserves the source proof of sub in the Stopped Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedProcess.lean#L132-L133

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

@[simp] theorem _root_.Prove2MeSourceProof.h_8bcd6e5fb489448c2a33ae53 [Sub E] {u v : ι → Ω → E} {τ : Ω → WithTop ι} :
    stoppedValue (u - v) τ = stoppedValue u τ - stoppedValue v τ := rfl
end stoppedValue

end MeasureTheory


