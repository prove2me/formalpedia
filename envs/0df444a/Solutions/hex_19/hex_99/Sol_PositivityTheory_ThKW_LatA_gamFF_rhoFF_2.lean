-- Prove2me | solution 2 for PositivityTheory.ThKW.LatA.gamFF_rhoFF
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:48:16.702481+00:00
-- url     : https://prove2.me/submissions/85f0fa4f-e184-4c1a-9b97-8c17c9c940b8

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_b1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSelfOfTrivial
import Definitions.hex_1b.hex_ba.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SumFourEqTrace
import Theorems.hex_85.hex_e9.Thm_GlobalTheory_FinLatSplitF_gamFF_rhoFF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
open GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LatA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {ψ : AddChar (AF F) ℂ}
theorem _root_.solution (hS : IsHermND σ JS) (p : GAF σ JS × GAF σ JT) (x y : XFF F E nS nT) :
    gamFF σ JS JT ξ₀ ψ (rhoFF σ JS JT p x) (rhoFF σ JS JT p y) = gamFF σ JS JT ξ₀ ψ x y := by
  first
  | exact (GlobalTheory.FinLatSplitF.gamFF_rhoFF hS ξ₀ ψ p x y)
  | (intros; exact (GlobalTheory.FinLatSplitF.gamFF_rhoFF hS ξ₀ ψ p x y))
  | (apply GlobalTheory.FinLatSplitF.gamFF_rhoFF <;> first | assumption | infer_instance)
