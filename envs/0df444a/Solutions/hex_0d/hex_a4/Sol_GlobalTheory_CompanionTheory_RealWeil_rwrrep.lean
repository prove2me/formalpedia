-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealWeil.rwrrep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:45.37924+00:00
-- url     : https://prove2.me/submissions/b216c136-6cdb-4bc6-a155-2776442f5d97

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
import Theorems.hex_bb.hex_8b.Thm_GlobalTheory_CompanionTheory_RealWeil_mem_m
import Theorems.hex_3e.hex_81.Thm_GlobalTheory_CompanionTheory_RealWeil_PL_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Ad3.K Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealWeil
open Filter Topology
open scoped FourierTransform
namespace GlobalTheory.CompanionTheory.RealWeil
theorem _root_.solution : RWRREP := fun g h hg hh Φ hΦ => ⟨mem_m hh hΦ, PL_all hg h hh Φ hΦ⟩
end GlobalTheory.CompanionTheory.RealWeil
