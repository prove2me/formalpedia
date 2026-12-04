-- Prove2me | Definitions.hex_83.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricGlue
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricGlue
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T20:19:15.037632+00:00
-- url     : https://prove2.me/theorems/836f13a7-cba3-5c43-a291-2df7b2441a5d
-- title:
--   Metric Glue
-- statement:
--   Definitions and structural lemmas for Metric Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/MetricGlue.lean

import Mathlib
import Definitions.hex_18.hex_88.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricLoc
import Definitions.hex_59.hex_1a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricPart
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Definitions.hex_53.hex_97.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricConj
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff
namespace GlobalTheory.AmbMetric
variable {k : Type} [CommRing k]
section Generic
variable {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {y : CxPts p σ}
end Generic
section Transport
variable {X : Scheme.{0}} {p : X ⟶ Sp k}
end Transport
section Glue
variable {P X : Scheme.{0}} {q : P ⟶ Sp k} {p : X ⟶ Sp k}
end Glue
section Conj
variable {P X : Scheme.{0}} {q : P ⟶ Sp k} {p : X ⟶ Sp k}
end Conj
end GlobalTheory.AmbMetric


