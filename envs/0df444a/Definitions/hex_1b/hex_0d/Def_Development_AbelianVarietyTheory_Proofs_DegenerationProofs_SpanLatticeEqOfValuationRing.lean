-- Prove2me | Definitions.hex_1b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanLatticeEqOfValuationRing
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanLatticeEqOfValuationRing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:42:26.936843+00:00
-- url     : https://prove2.me/theorems/1b0d265d-10eb-43a6-8d12-f8018bd0176c
-- title:
--   Span Lattice Eq Of Valuation Ring
-- statement:
--   Definitions and structural lemmas for Span Lattice Eq Of Valuation Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SpanLatticeEqOfValuationRing.lean

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
namespace GlobalTheory.ZH
end GlobalTheory.ZH


