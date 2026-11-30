-- Prove2me | Definitions.hex_ff.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedColumnAverageExists
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedColumnAverageExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T15:50:41.155175+00:00
-- url     : https://prove2.me/theorems/ffc18064-68e8-54e8-849d-67ff271749bb
-- title:
--   Twisted Column Average Exists
-- statement:
--   Definitions and structural lemmas for Twisted Column Average Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedColumnAverageExists.lean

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
open MeasureTheory Matrix Filter Topology PositivityTheory.JacquetShalikaLocal GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal
  GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.SatakeBound
end GlobalTheory.CompanionTheory.SatakeBound
end


