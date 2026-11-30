-- Prove2me | Definitions.hex_de.hex_0a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_Lint
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_Lint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:40:05.132511+00:00
-- url     : https://prove2.me/theorems/de0adc3e-2b23-5924-9057-1cb372c15bb3
-- title:
--   Lint
-- statement:
--   Definitions and structural lemmas for Lint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/Lint.lean

import Definitions.hex_d3.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise
namespace PositivityTheory.ThKG.Loc.KInv
open PositivityTheory.ThKCT.Unf
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Type} [TopologicalSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
  {μN : Measure N} [SigmaFinite μN] [IsFiniteMeasureOnCompacts μN] {nn : N → G} {ι : H →* G} {mm : T →* G} {χ : T →* ℝ≥0}
  (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
  (μT : Measure T) [μT.IsHaarMeasure]
end PositivityTheory.ThKG.Loc.KInv
end


