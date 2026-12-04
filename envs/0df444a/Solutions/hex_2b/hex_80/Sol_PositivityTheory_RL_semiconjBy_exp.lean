-- Prove2me | solution 1 for PositivityTheory.RL.semiconjBy_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:03:41.246733+00:00
-- url     : https://prove2.me/submissions/bccdfbca-2a45-4e63-998f-316186d3dcde

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines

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
open PositivityTheory PositivityTheory.RL
variable {ι : Type} [Fintype ι] [DecidableEq ι]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace PositivityTheory.RL
theorem _root_.solution {J X Y : Matrix ι ι ℂ} (h : SemiconjBy J X Y) : J * NormedSpace.exp X = NormedSpace.exp Y * J :=
  SemiconjBy.exp_right (𝔸 := Matrix ι ι ℂ) h
end PositivityTheory.RL
