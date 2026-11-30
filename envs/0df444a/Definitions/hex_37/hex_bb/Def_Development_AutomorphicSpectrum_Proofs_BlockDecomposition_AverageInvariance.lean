-- Prove2me | Definitions.hex_37.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageInvariance
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageInvariance
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:33:06.962291+00:00
-- url     : https://prove2.me/theorems/37bb259b-929c-5bf5-9fb2-dfd5eac80fcd
-- title:
--   Average Invariance
-- statement:
--   Definitions and structural lemmas for Average Invariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageInvariance.lean

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
namespace GlobalTheory.CompanionTheory.RgEisAvg
section Abstract
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
end Abstract
end GlobalTheory.CompanionTheory.RgEisAvg


