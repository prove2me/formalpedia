-- Prove2me | solution 1 for PositivityTheory.ThKW.SplitVacuumEigenvectors.commF_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:52:22.203485+00:00
-- url     : https://prove2.me/submissions/a9c7a26b-1d73-4745-b39e-3d43639438e7

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_05.hex_6e.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilOrthogonalFiniteCover
import Definitions.hex_ca.hex_04.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SplitPlaceThetaFunctionVacuumConjugatePlace
import Theorems.hex_37.hex_2d.Thm_GlobalTheory_HeisThetaF_symplOHF_zero_left
import Theorems.hex_8a.hex_eb.Thm_GlobalTheory_HeisThetaF_symplOHF_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitVacuumEigenvectors
open GlobalTheory.SplitInvFormF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {xi0 : E}
  {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKW.SplitVacuumEigenvectors
theorem _root_.solution (y : WOF F E nS nT) : commF σ JS JT xi0 ψ 0 y = 1 := by
  unfold commF
  rw [GlobalTheory.HeisThetaF.symplOHF_zero_left, GlobalTheory.HeisThetaF.symplOHF_zero_right, sub_zero, AddChar.map_zero_eq_one]
end PositivityTheory.ThKW.SplitVacuumEigenvectors
