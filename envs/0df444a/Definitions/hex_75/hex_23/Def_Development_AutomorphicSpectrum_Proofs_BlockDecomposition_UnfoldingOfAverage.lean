-- Prove2me | Definitions.hex_75.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfAverage
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfAverage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:09:19.709272+00:00
-- url     : https://prove2.me/theorems/75237a81-b945-567d-b7aa-864dcb0b79ae
-- title:
--   Unfolding Of Average
-- statement:
--   Definitions and structural lemmas for Unfolding Of Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfAverage.lean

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
noncomputable section
open MeasureTheory Filter Topology
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
namespace GlobalTheory.CompanionTheory.RgEisUnfold
section SlopeTestRemainingChoices
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
end SlopeTestRemainingChoices
end GlobalTheory.CompanionTheory.RgEisUnfold


