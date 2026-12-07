-- Prove2me | solution 2 for GlobalTheory.RadicalAlg.negAdj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:48.240992+00:00
-- url     : https://prove2.me/submissions/28833f8e-ed1e-41ca-9b6e-4a11de7ac5b3

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)
theorem solution (X : Matrix (Fin n) (Fin n) ℂ) : negAdj ε X = -(Jm ε * Xᴴ * Jm ε) := by 
  rfl
