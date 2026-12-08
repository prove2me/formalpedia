-- Prove2me | solution 3 for PositivityTheory.ThKW.Sw.swapOm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:56:31.36363+00:00
-- url     : https://prove2.me/submissions/228de441-3ecf-420a-8bc4-fe3104cf0e30

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_e1.hex_0d.Thm_GlobalTheory_DualSwap_swapOm_apply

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
theorem solution (om : GAF σ JS × GAF σ JT →* Module.End ℂ (WOF F E nS nT → ℂ)) (g : GAF σ JT') (h : GAF σ JS')
    (f : WOF F E nT nS → ℂ) :
    swapOm σ hS hT om (g, h) f = trW (om (dualG σ hS h, dualG σ hT g) (trW f)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold swapOm; try unfold trW; try unfold dualG; first | rfl | simp_all | ring | omega | grind | aesop)
