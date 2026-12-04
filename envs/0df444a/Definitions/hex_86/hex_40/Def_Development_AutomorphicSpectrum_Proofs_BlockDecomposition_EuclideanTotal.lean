-- Prove2me | Definitions.hex_86.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:03:54.630356+00:00
-- url     : https://prove2.me/theorems/86400dac-86bd-5b15-99df-f6116dc31702
-- title:
--   Euclidean Total
-- statement:
--   Definitions and structural lemmas for Euclidean Total, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EuclideanTotal.lean

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ComplexConjugate
namespace GlobalTheory.CompanionTheory.ThTot.EucT
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
end GlobalTheory.CompanionTheory.ThTot.EucT
end


