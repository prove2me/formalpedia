-- Prove2me | Definitions.hex_a9.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianFourierSelfDualAdelic
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianFourierSelfDualAdelic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:14.278593+00:00
-- url     : https://prove2.me/theorems/a970beda-b812-5572-900d-2bc43e1fbc28
-- title:
--   Gaussian Fourier Self Dual Adelic
-- statement:
--   Definitions and structural lemmas for Gaussian Fourier Self Dual Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaussianFourierSelfDualAdelic.lean

import Mathlib
import Definitions.hex_61.hex_79.Def_Development_WeilBound_CoreStatements_ThetaDilations_BoundedA
import Definitions.hex_71.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemma
import Definitions.hex_1e.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.Core0
section Theta
open GlobalTheory.CompanionTheory.SW.CoefTheta
end Theta
section Eis
open GlobalTheory.CompanionTheory.SW.CoefEis
end Eis
end GlobalTheory.CompanionTheory.SW.Core0


