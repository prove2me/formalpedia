-- Prove2me | solution 1 for PI.VolSemiDirect.W.Cj.nnreal_eq_one_of_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:57:17.464831+00:00
-- url     : https://prove2.me/submissions/315f9b64-172b-40b3-ae04-70208329f21d

import Mathlib
import Definitions.hex_9e.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_MapPhiOfModM
import Definitions.hex_2e.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_NnrealEqOneOfMulSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Cj
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Measure
open scoped NNReal
namespace PI.VolSemiDirect.W.Cj
theorem _root_.solution {x : ℝ≥0} (h : x * x = 1) : x = 1 := by
  have h' : (x : ℝ) * x = 1 := by exact_mod_cast h
  have : (x : ℝ) = 1 := by nlinarith [x.coe_nonneg]
  exact_mod_cast this
end PI.VolSemiDirect.W.Cj
