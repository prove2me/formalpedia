-- Prove2me | Definitions.hex_fe.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffDualNumberGraphReduction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffDualNumberGraphReduction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:41:20.629317+00:00
-- url     : https://prove2.me/theorems/fe8ba3d3-da13-5136-8f7b-35260e197e6c
-- title:
--   Mem Hodge Filtration Iff Dual Number Graph Reduction
-- statement:
--   Definitions and structural lemmas for Mem Hodge Filtration Iff Dual Number Graph Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHodgeFiltrationIffDualNumberGraphReduction.lean

import Mathlib
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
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
noncomputable section
namespace GlobalTheory.HTRealise
variable {k : Type} [Field k]
end GlobalTheory.HTRealise


