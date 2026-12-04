-- Prove2me | solution 1 for PositivityTheory.ThKF.Cart.Jm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:52.644825+00:00
-- url     : https://prove2.me/submissions/5c078003-ffaf-44d2-a4c8-f7dec1c5eb2c

import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Cart
variable {R S : ℕ} {β : Type} [Fintype β] [DecidableEq β]
namespace PositivityTheory.ThKF.Cart
theorem _root_.solution : Jm R S = Matrix.diagonal (Sum.elim (fun _ => (1 : ℂ)) fun _ => -1) := by
  have h : Jm R S = Matrix.fromBlocks 1 0 0 (-1) := rfl
  rw [h, ← Matrix.fromBlocks_diagonal, Matrix.diagonal_one, ← Matrix.diagonal_neg, Matrix.diagonal_one]
end PositivityTheory.ThKF.Cart
