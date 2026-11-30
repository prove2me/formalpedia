-- Prove2me | Definitions.hex_af.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProjMapProportionalSections
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProjMapProportionalSections
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:23.30955+00:00
-- url     : https://prove2.me/theorems/afcb03f8-810a-569d-ace8-b856c99fd47f
-- title:
--   Exists Proj Map Proportional Sections
-- statement:
--   Definitions and structural lemmas for Exists Proj Map Proportional Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsProjMapProportionalSections.lean

import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.ProjSpace GlobalTheory.Cartier
namespace GlobalTheory.ProjBlowup
variable {X W : Scheme.{0}} {L : LB X} {m : ℕ}
end GlobalTheory.ProjBlowup


