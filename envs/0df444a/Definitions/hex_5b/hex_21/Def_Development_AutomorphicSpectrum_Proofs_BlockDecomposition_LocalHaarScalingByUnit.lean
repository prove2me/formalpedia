-- Prove2me | Definitions.hex_5b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingByUnit
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingByUnit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:56.56552+00:00
-- url     : https://prove2.me/theorems/5b21bcd7-90e0-5636-b014-141d95e215c2
-- title:
--   Local Haar Scaling By Unit
-- statement:
--   Definitions and structural lemmas for Local Haar Scaling By Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHaarScalingByUnit.lean

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_51.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_BoxMulA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open scoped Pointwise
noncomputable section
namespace GlobalTheory.CompanionTheory.Haar
end GlobalTheory.CompanionTheory.Haar


