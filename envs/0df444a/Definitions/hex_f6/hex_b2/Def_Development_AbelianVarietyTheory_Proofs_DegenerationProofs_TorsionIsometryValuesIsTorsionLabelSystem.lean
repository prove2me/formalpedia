-- Prove2me | Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionIsometryValuesIsTorsionLabelSystem
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionIsometryValuesIsTorsionLabelSystem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:23:37.731751+00:00
-- url     : https://prove2.me/theorems/f6b26f10-8a2c-5a33-b1f0-92b76f30a13d
-- title:
--   Torsion Isometry Values Is Torsion Label System
-- statement:
--   Definitions and structural lemmas for Torsion Isometry Values Is Torsion Label System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionIsometryValuesIsTorsionLabelSystem.lean

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QvalAddTower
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
namespace GlobalTheory.ModelData
end GlobalTheory.ModelData


