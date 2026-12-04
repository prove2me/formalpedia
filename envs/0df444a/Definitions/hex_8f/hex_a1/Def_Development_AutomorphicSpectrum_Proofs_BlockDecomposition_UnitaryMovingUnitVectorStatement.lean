-- Prove2me | Definitions.hex_8f.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMovingUnitVectorStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMovingUnitVectorStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:19:35.137487+00:00
-- url     : https://prove2.me/theorems/8fa10d3e-c13c-5eaf-b188-3d84e89fe6a1
-- title:
--   Unitary Moving Unit Vector Statement
-- statement:
--   Definitions and structural lemmas for Unitary Moving Unit Vector Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMovingUnitVectorStatement.lean

import Mathlib
import Definitions.hex_75.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMovingUnitVector
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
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


