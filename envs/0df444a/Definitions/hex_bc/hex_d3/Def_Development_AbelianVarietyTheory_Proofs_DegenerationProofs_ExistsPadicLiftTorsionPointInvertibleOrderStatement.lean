-- Prove2me | Definitions.hex_bc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPadicLiftTorsionPointInvertibleOrderStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPadicLiftTorsionPointInvertibleOrderStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:05:41.362051+00:00
-- url     : https://prove2.me/theorems/bcd37156-253f-43c9-bcd2-2e611b668728
-- title:
--   Exists Padic Lift Torsion Point Invertible Order Statement
-- statement:
--   Definitions and structural lemmas for Exists Padic Lift Torsion Point Invertible Order Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPadicLiftTorsionPointInvertibleOrderStatement.lean

import Mathlib
import Definitions.hex_c1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPadicLiftTorsionPointInvertibleOrder
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_7a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrameUnit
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory


