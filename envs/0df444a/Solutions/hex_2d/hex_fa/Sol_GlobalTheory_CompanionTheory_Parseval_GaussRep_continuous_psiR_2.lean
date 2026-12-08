-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Parseval.GaussRep.continuous_psiR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:24.326481+00:00
-- url     : https://prove2.me/submissions/bca1ad4e-604f-4481-8c79-035b33fa7fb2

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeEqIntegralGau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.GaussRep
theorem solution : Continuous psiR := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold psiR; first | fun_prop | continuity | measurability | simp_all | aesop)
