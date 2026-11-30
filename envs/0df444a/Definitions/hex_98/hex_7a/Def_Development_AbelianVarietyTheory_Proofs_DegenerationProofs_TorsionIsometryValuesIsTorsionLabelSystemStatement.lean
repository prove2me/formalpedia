-- Prove2me | Definitions.hex_98.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionIsometryValuesIsTorsionLabelSystemStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionIsometryValuesIsTorsionLabelSystemStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:42:18.212183+00:00
-- url     : https://prove2.me/theorems/987a248a-a7cc-4a13-a8ba-98868e1e610a
-- title:
--   Torsion Isometry Values Is Torsion Label System Statement
-- statement:
--   Definitions and structural lemmas for Torsion Isometry Values Is Torsion Label System Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionIsometryValuesIsTorsionLabelSystemStatement.lean

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionIsometryValuesIsTorsionLabelSystem
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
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
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData


