-- Prove2me | Definitions.hex_cb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibreIntegralEq
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibreIntegralEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:47:36.298033+00:00
-- url     : https://prove2.me/theorems/cb8f6ed3-7765-59af-b4cb-88b5a0fbad4a
-- title:
--   Local Gram Fibre Integral Eq
-- statement:
--   Definitions and structural lemmas for Local Gram Fibre Integral Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGramFibreIntegralEq.lean

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_15.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicFibreFreeExtensionStatement
import Definitions.hex_ec.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCellOpenIndependentStatement
import Definitions.hex_35.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DisintegrationDensityExists
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_ad.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorelStatement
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStage.StageExt
open Set
end GlobalTheory.CompanionTheory.WeilSiegel.HypStage.StageExt
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStage.StageExt
open Set
end GlobalTheory.CompanionTheory.WeilSiegel.HypStage.StageExt


