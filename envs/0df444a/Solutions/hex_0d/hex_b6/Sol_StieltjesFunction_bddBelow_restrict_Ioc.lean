-- Prove2me | solution 1 for StieltjesFunction.bddBelow_restrict_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:51:31.587056+00:00
-- url     : https://prove2.me/submissions/d36f7382-5035-4332-b43f-b844adbfe6cd

import Definitions.hex_f1.hex_1c.Def_SourceProof_26776ff9c9e23bece7fe30f9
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

theorem solution (f : StieltjesFunction ι) :
    BddBelow (range (f.restrict (Ioc a b))) := by
  first
  | exact Prove2MeSourceProof.h_26776ff9c9e23bece7fe30f9
  | apply Prove2MeSourceProof.h_26776ff9c9e23bece7fe30f9 <;> assumption
