-- Prove2me | Definitions.hex_cd.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuous
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuous
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:05:19.338035+00:00
-- url     : https://prove2.me/theorems/cdee343d-6e9a-5784-a135-597e553a4d40
-- title:
--   Disintegration Parameter Continuous
-- statement:
--   Definitions and structural lemmas for Disintegration Parameter Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationParameterContinuous.lean

import Mathlib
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
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.FibParam
open Set Filter
end GlobalTheory.CompanionTheory.WeilSiegel.FibParam


