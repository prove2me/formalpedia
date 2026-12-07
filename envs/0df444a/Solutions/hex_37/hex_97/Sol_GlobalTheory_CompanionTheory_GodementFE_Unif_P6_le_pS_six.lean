-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.Unif.P6_le_pS_six
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:31.784912+00:00
-- url     : https://prove2.me/submissions/3bd129c5-6e56-4e24-8d54-8c16340ed9a8

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Theorems.hex_cb.hex_eb.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_sup_le_pS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.Unif
namespace GlobalTheory.CompanionTheory.GodementFE.Unif
theorem _root_.solution (f : Sp) : P6 f ≤ pS 6 f := by
  refine sup_le_pS _ (fun i hi => ?_) f
  have h := Finset.mem_Iic.1 hi
  have h1 : i.1 ≤ 6 := h.1
  have h2 : i.2 ≤ 0 := h.2
  exact ⟨h1, by omega⟩
end GlobalTheory.CompanionTheory.GodementFE.Unif
