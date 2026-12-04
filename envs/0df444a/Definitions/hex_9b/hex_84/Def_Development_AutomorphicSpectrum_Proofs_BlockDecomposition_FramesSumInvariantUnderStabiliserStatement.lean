-- Prove2me | Definitions.hex_9b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FramesSumInvariantUnderStabiliserStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FramesSumInvariantUnderStabiliserStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:26:35.169027+00:00
-- url     : https://prove2.me/theorems/9b84fd72-2b17-5194-a24e-743408ce62f9
-- title:
--   Frames Sum Invariant Under Stabiliser Statement
-- statement:
--   Definitions and structural lemmas for Frames Sum Invariant Under Stabiliser Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FramesSumInvariantUnderStabiliserStatement.lean

import Mathlib
import Definitions.hex_3e.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FramesSumInvariantUnderStabiliser
import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage


