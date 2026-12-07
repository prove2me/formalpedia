-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwoByTwoMajorant.majorant_integrand_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:03.026145+00:00
-- url     : https://prove2.me/submissions/b22d13df-6341-4cfb-97df-bac503ccb49f

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_82.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable
import Theorems.hex_15.hex_2c.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_phi_nonneg
import Theorems.hex_77.hex_be.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_aa_nonneg
import Theorems.hex_5e.hex_4f.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_bb_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwoByTwoMajorant
namespace GlobalTheory.CompanionTheory.TwoByTwoMajorant
theorem _root_.solution (σ x p y u : ℝ) : 0 ≤ G0 σ x p y u :=
  mul_nonneg (mul_nonneg (aa_nonneg _ _) (bb_nonneg _)) (phi_nonneg _ _)
end GlobalTheory.CompanionTheory.TwoByTwoMajorant
