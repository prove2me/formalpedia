-- Prove2me | Definitions.hex_d0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberHodgeSummandEqGraphCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberHodgeSummandEqGraphCoordinates
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T01:08:50.018722+00:00
-- url     : https://prove2.me/theorems/d02c068f-fc99-5de4-a019-f64f1479f055
-- title:
--   Dual Number Hodge Summand Eq Graph Coordinates
-- statement:
--   Definitions and structural lemmas for Dual Number Hodge Summand Eq Graph Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberHodgeSummandEqGraphCoordinates.lean

import Mathlib
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_c5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffReductionGluedFilHtObject
import Definitions.hex_16.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphFiltrationOrderStable
import Definitions.hex_0b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RedPullConstMorVPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
namespace GlobalTheory.HTGlueLie
variable {k : Type} [Field k] {A₀ : Over (Sp k)} [GrpObj A₀]
end GlobalTheory.HTGlueLie


