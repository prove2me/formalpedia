-- Prove2me | solution 1 for StieltjesFunction.iSup_restrict_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:51:36.568254+00:00
-- url     : https://prove2.me/submissions/1ac1e456-9638-4284-8bcf-ddf38cda3cc9

import Definitions.hex_8a.hex_b9.Def_SourceProof_64d247c63b1c0d336327846d
import Definitions.hex_1f.hex_03.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F000

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-! # The Keneral Associated with a Process

-/


open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}

theorem solution (f : StieltjesFunction ι) (hab : a < b) :
    ⨆ i, (f.restrict (Ioc a b)) i = f b := by
  first
  | exact Prove2MeSourceProof.h_64d247c63b1c0d336327846d
  | apply Prove2MeSourceProof.h_64d247c63b1c0d336327846d <;> assumption
