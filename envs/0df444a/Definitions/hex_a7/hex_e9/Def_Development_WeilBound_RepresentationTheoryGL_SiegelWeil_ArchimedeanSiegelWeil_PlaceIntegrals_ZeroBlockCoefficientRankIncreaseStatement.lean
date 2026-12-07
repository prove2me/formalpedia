-- Prove2me | Definitions.hex_a7.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientRankIncreaseStatement
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientRankIncreaseStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T18:37:01.826216+00:00
-- url     : https://prove2.me/theorems/a7e910f6-370f-5cd5-a1d6-85277eb46640
-- title:
--   Zero Block Coefficient Rank Increase Statement
-- statement:
--   Definitions and structural lemmas for Zero Block Coefficient Rank Increase Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeil/ArchimedeanSiegelWeil/PlaceIntegrals/ZeroBlockCoefficientRankIncreaseStatement.lean

import Definitions.hex_91.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientRankIncrease
import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free


