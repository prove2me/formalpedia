-- Prove2me | Definitions.hex_8e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordGeneratorAbelianPartAtLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordGeneratorAbelianPartAtLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:57:28.79831+00:00
-- url     : https://prove2.me/theorems/8e27330f-14df-5f88-8c23-115c83ffd853
-- title:
--   Exists Mumford Generator Abelian Part At Level
-- statement:
--   Definitions and structural lemmas for Exists Mumford Generator Abelian Part At Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMumfordGeneratorAbelianPartAtLevel.lean

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MK
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointAbelianPartAndClassifyingMapLinear
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordGeneratorAbelianPartAtLevelImports
import Definitions.hex_b4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedUniformisationIsoOneLevelStatement
import Definitions.hex_8f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorMultiplicativeOnQuotientKernelStatement
import Definitions.hex_2c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorTorusInvariantOfMultiplicativeStatement
import Definitions.hex_78.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescendedGeneratorThickenedAbelianPartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
open GlobalTheory.HomMum


