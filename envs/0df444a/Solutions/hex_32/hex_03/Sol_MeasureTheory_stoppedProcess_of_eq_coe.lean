-- Prove2me | solution 1 for MeasureTheory.stoppedProcess_of_eq_coe
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:15:14.502055+00:00
-- url     : https://prove2.me/submissions/61faa6c8-8fb1-4fa4-b8fb-cfb2e009c808

import Definitions.hex_1d.hex_67.Def_SourceProof_1065c20884e55a662190fcbc
import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Stopping



open MeasureTheory Filter
open scoped ENNReal Topology

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Nonempty ι]
  {τ : Ω → WithTop ι} {ω : Ω} {t : ι} {X Y : ι → Ω → E}



variable [LinearOrder ι]

theorem solution (s : ι) (hτ : τ ω = t) :
    stoppedProcess X τ s ω = X (min s t) ω := by
  first
  | exact Prove2MeSourceProof.h_1065c20884e55a662190fcbc
  | apply Prove2MeSourceProof.h_1065c20884e55a662190fcbc <;> assumption
