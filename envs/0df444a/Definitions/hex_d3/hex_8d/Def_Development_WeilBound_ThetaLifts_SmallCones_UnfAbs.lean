-- Prove2me | Definitions.hex_d3.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
-- name    : Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:36.17043+00:00
-- url     : https://prove2.me/theorems/d38d8184-0f9c-5e8d-823e-ffc99a15d88c
-- title:
--   Unf Abs
-- statement:
--   Definitions and structural lemmas for Unf Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/UnfAbs.lean

import Definitions.hex_7d.hex_13.Def_Development_WeilBound_ThetaLifts_SmallCones_RightOfCompact
import Definitions.hex_6e.hex_76.Def_Development_WeilBound_CoreStatements_ThetaDilations_Nuabs
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set
open scoped ENNReal NNReal Pointwise
namespace PositivityTheory.ThKCT.Unf
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N : Type} [TopologicalSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
structure Par (μN : Measure N) (nn : N → G) (ι : H →* G) (mm : T →* G) (χ : T →* ℝ≥0) : Prop where
  cn : Continuous nn
  ci : Continuous ι
  cm : Continuous mm
  cχ : Continuous χ
  emb : IsClosedEmbedding fun z : N × H × T => nn z.1 * ι z.2.1 * mm z.2.2
  h1 : ∀ p, ∃ L : N → N, MeasurePreserving L μN μN ∧ ∀ x, nn p * nn x = nn (L x)
  h2 : ∀ u, ∃ L : N → N, MeasurePreserving L μN μN ∧ ∀ x, ι u * nn x = nn (L x) * ι u
  h3 : ∀ t, ∃ L : N → N, Measurable L ∧ μN.map L = χ t • μN ∧ ∀ x, mm t * nn x = nn (L x) * mm t
  h4 : ∀ u t, mm t * ι u = ι u * mm t
  ne : μN ≠ 0
variable {μN : Measure N} [SigmaFinite μN] [IsFiniteMeasureOnCompacts μN] {nn : N → G} {ι : H →* G} {mm : T →* G} {χ : T →* ℝ≥0}
  (ν : Measure G) [ν.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] (μT : Measure T) [μT.IsHaarMeasure]
end PositivityTheory.ThKCT.Unf


