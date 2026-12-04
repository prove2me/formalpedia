-- Prove2me | Definitions.hex_a5.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrinciple
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrinciple
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:11:10.228787+00:00
-- url     : https://prove2.me/theorems/a58e1048-c769-55c7-9f2c-f89688a6c235
-- title:
--   Hasse Principle
-- statement:
--   Definitions and structural lemmas for Hasse Principle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HassePrinciple.lean

import Mathlib
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_fd.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwMeasPlaneOfNotRepresented
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology PositivityTheory.Rg.Mass
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.MassHasse
end GlobalTheory.CompanionTheory.SW.MassHasse


