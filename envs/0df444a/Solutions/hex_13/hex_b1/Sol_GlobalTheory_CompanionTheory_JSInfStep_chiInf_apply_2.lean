-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.JSInfStep.chiInf_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:34:03.085577+00:00
-- url     : https://prove2.me/submissions/5516ecf6-1ded-4955-9160-ff74022ea726

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_16.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSInfStep
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
theorem solution (ψ : AddChar (Ad E) ℂ) (z : Cinf E) : chiInf ψ z = ψ (sInf E z) := by 
  rfl
