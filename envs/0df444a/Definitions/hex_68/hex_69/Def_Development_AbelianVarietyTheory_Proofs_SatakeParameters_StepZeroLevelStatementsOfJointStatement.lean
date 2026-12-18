-- Prove2me | Definitions.hex_68.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLevelStatementsOfJointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLevelStatementsOfJointStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T22:43:49.277638+00:00
-- url     : https://prove2.me/theorems/68695022-2272-5ead-abb7-7d3abc63851d
-- title:
--   Step Zero Level Statements Of Joint Statement
-- statement:
--   Definitions and structural lemmas for Step Zero Level Statements Of Joint Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepZeroLevelStatementsOfJointStatement.lean

import Mathlib
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLevelStatementsOfJoint
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_56.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Definitions.hex_e0.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_TwistedLevelAgreement_StepInTwK
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_d9.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StabilisesColumnBaseLatticeIffFirstFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


