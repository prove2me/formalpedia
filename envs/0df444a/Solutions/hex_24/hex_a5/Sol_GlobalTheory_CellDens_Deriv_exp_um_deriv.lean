-- Prove2me | solution 1 for GlobalTheory.CellDens.Deriv.exp_um_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:11:09.973237+00:00
-- url     : https://prove2.me/submissions/93184f25-fac4-49fd-9f78-0e975b1bf96b

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSumma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.Deriv
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.CellDens.Deriv
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (L : E →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ) :
    HasStrictFDerivAt (fun v => NormedSpace.exp (L v)) (LinearMap.toContinuousLinearMap L) 0 := by
  have h1 : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin m) (Fin m) ℂ → _)
      (1 : Matrix (Fin m) (Fin m) ℂ →L[ℝ] Matrix (Fin m) (Fin m) ℂ)
      (LinearMap.toContinuousLinearMap L 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  exact h1.comp 0 (LinearMap.toContinuousLinearMap L).hasStrictFDerivAt
end GlobalTheory.CellDens.Deriv
