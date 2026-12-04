-- Prove2me | Definitions.hex_b0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsArcFamilyPointWithFramesProofStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsArcFamilyPointWithFramesProofStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:52:36.064622+00:00
-- url     : https://prove2.me/theorems/b0603a63-7595-596e-baf7-290a2c866856
-- title:
--   Exists Arc Family Point With Frames Proof Statement
-- statement:
--   Definitions and structural lemmas for Exists Arc Family Point With Frames Proof Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsArcFamilyPointWithFramesProofStatement.lean

import Mathlib
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsArcFamilyPointWithFramesProof
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj


