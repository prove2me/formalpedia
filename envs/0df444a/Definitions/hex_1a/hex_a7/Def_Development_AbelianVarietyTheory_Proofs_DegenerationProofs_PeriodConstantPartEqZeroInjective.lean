-- Prove2me | Definitions.hex_1a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PeriodConstantPartEqZeroInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PeriodConstantPartEqZeroInjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:13:53.298416+00:00
-- url     : https://prove2.me/theorems/1aa733ed-1498-4ddd-8494-034440c16c91
-- title:
--   Period Constant Part Eq Zero Injective
-- statement:
--   Definitions and structural lemmas for Period Constant Part Eq Zero Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PeriodConstantPartEqZeroInjective.lean

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
namespace GlobalTheory.Ex.Arch
end GlobalTheory.Ex.Arch


