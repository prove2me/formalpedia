-- Prove2me | Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentExtendByUnitVector
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentExtendByUnitVector
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:08:19.643296+00:00
-- url     : https://prove2.me/theorems/48b0467e-4084-5277-8fd6-23969238e91f
-- title:
--   Linear Independent Extend By Unit Vector
-- statement:
--   Definitions and structural lemmas for Linear Independent Extend By Unit Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearIndependentExtendByUnitVector.lean

import Mathlib
import Definitions.hex_df.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureData
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ GlobalTheory.CompanionTheory.SW.StageF GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SW.PiLocalization₂.VecFree
variable {K : Type} [CommRing K] {M n : ℕ}
end GlobalTheory.CompanionTheory.SW.PiLocalization₂.VecFree


