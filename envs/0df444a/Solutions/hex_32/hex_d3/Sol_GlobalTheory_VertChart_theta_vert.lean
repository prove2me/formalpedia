-- Prove2me | solution 1 for GlobalTheory.VertChart.theta_vert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:15:13.115677+00:00
-- url     : https://prove2.me/submissions/beda4bcc-3cbe-4df4-b2f0-73ac51cf1666

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartWeightCurvature
import Theorems.hex_00.hex_70.Thm_GlobalTheory_VertChart_mdel_zero_vec
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram Filter Topology
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.VertChart
variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι]
namespace GlobalTheory.VertChart
theorem _root_.solution (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (π : E → ι → ℂ)
    (e : E → Matrix (Fin n) (Fin n) ℂ) (y ξ : E) (h : fderiv ℂ π y ξ = 0) :
    thetaOneZero H π e y ξ = (e y)⁻¹ * mdel e y ξ := by
  have : conn H (π y) 0 = 0 := by simp [conn, mdel_zero_vec]
  simp [thetaOneZero, h, this]
end GlobalTheory.VertChart
