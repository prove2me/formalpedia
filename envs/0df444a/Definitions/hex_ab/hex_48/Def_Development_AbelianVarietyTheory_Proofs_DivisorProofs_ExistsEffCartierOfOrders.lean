-- Prove2me | Definitions.hex_ab.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffCartierOfOrders
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffCartierOfOrders
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:03:01.292845+00:00
-- url     : https://prove2.me/theorems/ab48b75f-e9b8-56ad-92f7-00979bc3060d
-- title:
--   Exists Eff Cartier Of Orders
-- statement:
--   Definitions and structural lemmas for Exists Eff Cartier Of Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEffCartierOfOrders.lean

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CodimOneGenerizationStalk
import Definitions.hex_ff.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_MemRangeOfForallHeightOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor
namespace GlobalTheory.Poinc.TraitGlue
end GlobalTheory.Poinc.TraitGlue


