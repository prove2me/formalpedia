-- Prove2me | Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:11.976827+00:00
-- url     : https://prove2.me/theorems/a9a7f2f7-6638-5baf-9ca6-f8b55eabdca8
-- title:
--   Abs Integral Translates Bound
-- statement:
--   Definitions and structural lemmas for Abs Integral Translates Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsIntegralTranslatesBound.lean

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Definitions.hex_ec.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealLocalFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Set
open Ad3 Ad3.LR Ad3.LR.C
namespace GlobalTheory.CompanionTheory.AbsWm
open GlobalTheory.CompanionTheory.WmFE (jj nn)
end GlobalTheory.CompanionTheory.AbsWm


