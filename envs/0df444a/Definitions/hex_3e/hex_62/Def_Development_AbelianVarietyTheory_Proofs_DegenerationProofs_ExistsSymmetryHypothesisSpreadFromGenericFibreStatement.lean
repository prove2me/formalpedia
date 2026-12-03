-- Prove2me | Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetryHypothesisSpreadFromGenericFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetryHypothesisSpreadFromGenericFibreStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:47:36.037198+00:00
-- url     : https://prove2.me/theorems/3e6223a1-ffd5-5014-8f1d-685008e7b00f
-- title:
--   Exists Symmetry Hypothesis Spread From Generic Fibre Statement
-- statement:
--   Definitions and structural lemmas for Exists Symmetry Hypothesis Spread From Generic Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSymmetryHypothesisSpreadFromGenericFibreStatement.lean

import Mathlib
import Definitions.hex_1a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetryHypothesisSpreadFromGenericFibre
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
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
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory


