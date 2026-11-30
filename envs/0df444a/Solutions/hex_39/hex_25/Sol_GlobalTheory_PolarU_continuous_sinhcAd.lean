-- Prove2me | solution 1 for GlobalTheory.PolarU.continuous_sinhcAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:40:33.540133+00:00
-- url     : https://prove2.me/submissions/72810bee-9311-4b25-be9d-0aba57fb300f

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_e3.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousPolarCoordinatesJacobian
import Theorems.hex_45.hex_80.Thm_GlobalTheory_PolarU_continuous_sinhc_series
import Theorems.hex_3f.hex_66.Thm_GlobalTheory_PolarU_continuous_adMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Matrix.Norms.Operator
namespace GlobalTheory.PolarU
theorem _root_.solution (p q : ℕ) : Continuous (sinhcAd : Mat p q → _) := by
  unfold sinhcAd
  exact continuous_sinhc_series.comp (continuous_adMat p q)
end GlobalTheory.PolarU
