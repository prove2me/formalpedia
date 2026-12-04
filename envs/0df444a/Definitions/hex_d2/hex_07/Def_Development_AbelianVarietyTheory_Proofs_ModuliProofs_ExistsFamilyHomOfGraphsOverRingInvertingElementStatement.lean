-- Prove2me | Definitions.hex_d2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyHomOfGraphsOverRingInvertingElementStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyHomOfGraphsOverRingInvertingElementStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:53:11.000815+00:00
-- url     : https://prove2.me/theorems/d207a70d-0619-5518-8bb1-dd4f96e0ceb0
-- title:
--   Exists Family Hom Of Graphs Over Ring Inverting Element Statement
-- statement:
--   Definitions and structural lemmas for Exists Family Hom Of Graphs Over Ring Inverting Element Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsFamilyHomOfGraphsOverRingInvertingElementStatement.lean

import Mathlib
import Definitions.hex_b9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyHomOfGraphsOverRingInvertingElement
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseOfDenseP
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZM.NearBuild


