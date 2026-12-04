-- Prove2me | Definitions.hex_e1.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeInvariance
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeInvariance
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:01:37.963618+00:00
-- url     : https://prove2.me/theorems/e1ed0988-d3b9-515b-bf2f-bdb2bf3f7c01
-- title:
--   Similitude Invariance
-- statement:
--   Definitions and structural lemmas for Similitude Invariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimilitudeInvariance.lean

import Mathlib
import Definitions.hex_d7.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalHHermScal
import Definitions.hex_09.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeBetweenNonemptySpheresStatement
import Definitions.hex_72.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureIndependentChoicesStatement
import Definitions.hex_12.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureSimilitudeStatement
import Definitions.hex_a5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFibreMeasureLocalStatement
import Definitions.hex_2e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeScalingHermitianMeasureStatement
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
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.MassSimil
end GlobalTheory.CompanionTheory.SW.MassSimil
end


