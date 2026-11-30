-- Prove2me | Definitions.hex_bc.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnAverageHermitianPositive
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnAverageHermitianPositive
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:50:51.035333+00:00
-- url     : https://prove2.me/theorems/bc9caddf-1957-5c93-a300-43504c3647bf
-- title:
--   Column Average Hermitian Positive
-- statement:
--   Definitions and structural lemmas for Column Average Hermitian Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnAverageHermitianPositive.lean

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel ComplexConjugate
namespace GlobalTheory.CompanionTheory.JSBoundStep
end GlobalTheory.CompanionTheory.JSBoundStep
end


