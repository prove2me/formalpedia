-- Prove2me | Definitions.hex_04.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHtHalfSub
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHtHalfSub
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:46:45.166123+00:00
-- url     : https://prove2.me/theorems/043e1a90-1b06-5073-b025-28b6d7c25d33
-- title:
--   Is Ht Half Sub
-- statement:
--   Definitions and structural lemmas for Is Ht Half Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHtHalfSub.lean

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
namespace GlobalTheory.CompanionTheory.EisJMir
section Gen
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
end Gen
end GlobalTheory.CompanionTheory.EisJMir


