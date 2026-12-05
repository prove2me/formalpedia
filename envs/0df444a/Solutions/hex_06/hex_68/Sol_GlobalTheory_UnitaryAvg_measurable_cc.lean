-- Prove2me | solution 1 for GlobalTheory.UnitaryAvg.measurable_cc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:27:06.532244+00:00
-- url     : https://prove2.me/submissions/cde46ccf-cd09-413e-bb79-ef0a24f7d718

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_67.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitaryStatement
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants
import Theorems.hex_1d.hex_f7.Thm_GlobalTheory_UnitaryAvg_measurable_det
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
variable {ι : Type} [Fintype ι] {K : Type} [Group K] [MeasurableSpace K] {a d : ℕ}
theorem solution (n : ι → ℕ) (ρ : K →* (ι → Matrix.unitaryGroup (Fin a) ℂ))
    (hρ : ∀ τ i j, Measurable fun g => (ρ g τ : Matrix (Fin a) (Fin a) ℂ) i j) : Measurable (cc n ρ) := by
  unfold cc
  refine Finset.measurable_prod _ fun τ _ => ?_
  simp only [zpow_neg, zpow_natCast]
  exact ((measurable_det ρ hρ τ).pow_const _).inv
