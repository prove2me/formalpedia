-- Prove2me | solution 1 for GlobalTheory.RemoveBlock.low_above
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:21:49.279767+00:00
-- url     : https://prove2.me/submissions/6b6294e7-af5d-4a2f-a7bf-ddc7a40c4cba

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
import Theorems.hex_63.hex_5b.Thm_GlobalTheory_RemoveBlock_grid_b_le
import Theorems.hex_dd.hex_cf.Thm_GlobalTheory_RemoveBlock_grid_be
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
variable (D : D7) (τ : D.what₂.Tau) {j : ℕ} (hj : j < D.R.m)
include hj
theorem solution {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ j + 1) :
    -((grid D τ).e (j + 1) : ℚ) + ((D.R.t : ℚ) + 3) / 2 ≤ -((grid D τ).b l : ℚ) := by
  have := grid_be D τ (l := j + 1) (by omega) (by omega)
  have := grid_b_le D τ h1 h2 (by omega)
  linarith
