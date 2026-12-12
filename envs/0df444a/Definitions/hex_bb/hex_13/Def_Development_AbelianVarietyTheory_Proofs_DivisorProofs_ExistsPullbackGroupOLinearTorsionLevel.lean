-- Prove2me | Definitions.hex_bb.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackGroupOLinearTorsionLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackGroupOLinearTorsionLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:49:51.331577+00:00
-- url     : https://prove2.me/theorems/bb13253c-460d-5328-a0dc-244802bcfd1a
-- title:
--   Exists Pullback Group OLinear Torsion Level
-- statement:
--   Definitions and structural lemmas for Exists Pullback Group OLinear Torsion Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullbackGroupOLinearTorsionLevel.lean

import Mathlib
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiFor
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UPel.HT.LevPull
end GlobalTheory.UPel.HT.LevPull


