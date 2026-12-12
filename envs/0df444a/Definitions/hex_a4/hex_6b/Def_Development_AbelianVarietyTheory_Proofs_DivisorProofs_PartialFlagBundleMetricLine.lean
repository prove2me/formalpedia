-- Prove2me | Definitions.hex_a4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagBundleMetricLine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagBundleMetricLine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:43:40.603559+00:00
-- url     : https://prove2.me/theorems/a46b89d7-e971-5ca2-a21e-9ce94eec2a0b
-- title:
--   Partial Flag Bundle Metric Line
-- statement:
--   Definitions and structural lemmas for Partial Flag Bundle Metric Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFlagBundleMetricLine.lean

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_ff.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassifyingMapSymplecticLevelEquivariant
import Definitions.hex_90.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFinitePresentationOfIsQProjOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
namespace GlobalTheory.UPel.HT.ES
end GlobalTheory.UPel.HT.ES


