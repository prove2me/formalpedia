-- Prove2me | Definitions.hex_b4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConditionsAtStandardKernelComparisonTrueColumns
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConditionsAtStandardKernelComparisonTrueColumns
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:10:28.284567+00:00
-- url     : https://prove2.me/theorems/b4672588-abcd-5100-94de-80327fb245f5
-- title:
--   Conditions At Standard Kernel Comparison True Columns
-- statement:
--   Definitions and structural lemmas for Conditions At Standard Kernel Comparison True Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConditionsAtStandardKernelComparisonTrueColumns.lean

import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_eb.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnSidePropertiesTrueColumnsStatement
import Definitions.hex_55.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardKernelDataWithStandardReadersStatement
import Definitions.hex_8d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefficientFieldConditionOfStandardKernelCompariStatement
import Definitions.hex_1a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueChainComplexFormsStabiliserLawStatement
import Definitions.hex_f1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueChainStabilisersEqStandardReaderPointsStatement
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


