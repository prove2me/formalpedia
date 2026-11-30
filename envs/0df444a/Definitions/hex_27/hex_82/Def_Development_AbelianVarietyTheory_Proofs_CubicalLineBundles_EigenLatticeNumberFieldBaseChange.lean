-- Prove2me | Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EigenLatticeNumberFieldBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EigenLatticeNumberFieldBaseChange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:06:55.909715+00:00
-- url     : https://prove2.me/theorems/278295ea-9cb4-4a93-a712-3682596eca45
-- title:
--   Eigen Lattice Number Field Base Change
-- statement:
--   Definitions and structural lemmas for Eigen Lattice Number Field Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/EigenLatticeNumberFieldBaseChange.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory.CM
end GlobalTheory.CM


