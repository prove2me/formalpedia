-- Prove2me | Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductLintegralLimit
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductLintegralLimit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:55:50.414478+00:00
-- url     : https://prove2.me/theorems/f7700b8a-3a3f-58b5-b1c4-48315d8cfa2a
-- title:
--   Euler Product Lintegral Limit
-- statement:
--   Definitions and structural lemmas for Euler Product Lintegral Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerProductLintegralLimit.lean

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_20.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompact
import Definitions.hex_1e.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjections
import Definitions.hex_1c.hex_19.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PureAdelicFunctionMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimMeas
section Alg
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Alg
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimMeas


