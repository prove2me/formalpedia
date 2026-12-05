-- Prove2me | solution 1 for GlobalTheory.RemoveBlock.grid_b_lt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:25:44.141917+00:00
-- url     : https://prove2.me/submissions/eb30be4e-b5cc-47aa-9fd5-2bc4f8fa74a7

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
import Theorems.hex_ca.hex_c5.Thm_GlobalTheory_RemoveBlock_grid_bb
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
variable (D : D7) (τ : D.what₂.Tau)
theorem solution (hS : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D) {l l' : ℕ} (h1 : 1 ≤ l) (h : l < l') (h2 : l' ≤ D.R.m) :
    ((grid D τ).b l : ℚ) + 2 * (bigN D : ℚ) ^ 3 < (grid D τ).b l' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  induction d with
  | zero => have := grid_bb D τ hS h1 h2; linarith
  | succ d ih =>
    have := ih (by omega) (by omega)
    have h3 := grid_bb D τ hS (l := l + d + 1) (by omega) (by omega)
    have h4 : (0 : ℚ) ≤ 2 * (bigN D : ℚ) ^ 3 := by positivity
    rw [show l + (d + 1) + 1 = l + d + 1 + 1 by ring]
    linarith
