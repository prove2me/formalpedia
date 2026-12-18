-- Prove2me | Definitions.hex_be.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMapPullO1Power
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMapPullO1Power
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T23:37:53.123498+00:00
-- url     : https://prove2.me/theorems/befa1781-3536-52ad-8e07-c26173950126
-- title:
--   Theta Map Pull O1 Power
-- statement:
--   Definitions and structural lemmas for Theta Map Pull O1 Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMapPullO1Power.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_e8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelSemiAbelianRelDimCotangentVectorBundleStatement
import Definitions.hex_a7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfIsoOnRationalModelComponentsStatement
import Definitions.hex_bb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetInvariantDiffIsoHodgeLineBundleStatement
import Definitions.hex_b2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMapPullO1PowerHodgeStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ThetaPullback
end GlobalTheory.ThetaPullback


