-- Prove2me | solution 3 for PositivityTheory.RL.frameEx
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T05:47:21.290549+00:00
-- url     : https://prove2.me/submissions/51960e0d-2a23-4749-82b6-03c96e062ae4

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Theorems.hex_21.hex_7e.Thm_GlobalTheory_T_cartanEigen_orthonormalFrame_exists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL
open _root_.PositivityTheory.RL.Frame
theorem _root_.solution : GlobalTheory.RealLift.FrameEx := by
  first
  | exact GlobalTheory.T.cartanEigen_orthonormalFrame_exists
  | (intros; exact GlobalTheory.T.cartanEigen_orthonormalFrame_exists)
  | (apply GlobalTheory.T.cartanEigen_orthonormalFrame_exists <;> first | assumption | infer_instance)
