-- Prove2me | Definitions.hex_1c.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceGramUnitScaling
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceGramUnitScaling
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:43:59.896054+00:00
-- url     : https://prove2.me/theorems/1ce1ee49-4f29-5849-be96-89c0bdbf4233
-- title:
--   Trace Gram Unit Scaling
-- statement:
--   Definitions and structural lemmas for Trace Gram Unit Scaling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceGramUnitScaling.lean

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_4d.hex_d4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormula
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.AvgFree.Dilate
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
end GlobalTheory.CompanionTheory.AvgFree.Dilate


