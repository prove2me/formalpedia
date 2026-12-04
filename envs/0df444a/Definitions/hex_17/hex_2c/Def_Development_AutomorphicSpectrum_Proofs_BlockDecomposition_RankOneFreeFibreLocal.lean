-- Prove2me | Definitions.hex_17.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneFreeFibreLocal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneFreeFibreLocal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:43:34.093088+00:00
-- url     : https://prove2.me/theorems/172c9ad6-bcf8-5849-936e-3046d78a1c15
-- title:
--   Rank One Free Fibre Local
-- statement:
--   Definitions and structural lemmas for Rank One Free Fibre Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneFreeFibreLocal.lean

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_4d.hex_d4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.LengthFibre
open GlobalTheory.CompanionTheory.SW.FibreRatio
end GlobalTheory.CompanionTheory.WeilSiegel.Free.LengthFibre
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free
end GlobalTheory.CompanionTheory.WeilSiegel.Free


