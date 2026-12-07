-- Prove2me | solution 1 for PositivityTheory.ThKW.Sw.actO_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:51:31.984435+00:00
-- url     : https://prove2.me/submissions/96a135c0-31b9-46f9-97e0-a9358facac7a

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_95.hex_2e.Thm_PositivityTheory_ThKW_Sw_mt_dualG
import Theorems.hex_3a.hex_08.Thm_PositivityTheory_ThKW_Sw_mt_dualG_inv
import Theorems.hex_97.hex_61.Thm_GlobalTheory_DualSwap_mt_dualG
import Theorems.hex_c1.hex_e8.Thm_GlobalTheory_DualSwap_mt_dualG_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
open Formalism.IndefR.DatumF GlobalTheory.DualSwap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
variable {nS nT : ℕ} {JS JS' : Matrix (Fin nS) (Fin nS) E} {JT JT' : Matrix (Fin nT) (Fin nT) E}
  (hS : JS'ᵀ * JS = 1) (hT : JT'ᵀ * JT = 1) (ξ₀ : E) (ψ : AddChar (AF F) ℂ)
include hS hT
namespace PositivityTheory.ThKW.Sw
theorem _root_.solution (g : GAF σ JT') (h : GAF σ JS') (x : WOF F E nT nS) :
    actOF σ JS JT (dualG σ hS h) (dualG σ hT g) xᵀ = (actOF σ JT' JS' g h x)ᵀ := by
  unfold actOF
  rw [mt_dualG, mt_dualG_inv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
end PositivityTheory.ThKW.Sw
