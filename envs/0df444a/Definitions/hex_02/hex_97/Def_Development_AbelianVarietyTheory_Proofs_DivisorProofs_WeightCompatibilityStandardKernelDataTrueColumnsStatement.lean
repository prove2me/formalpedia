-- Prove2me | Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightCompatibilityStandardKernelDataTrueColumnsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightCompatibilityStandardKernelDataTrueColumnsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T16:00:06.167144+00:00
-- url     : https://prove2.me/theorems/0297d68e-e786-59f0-9df7-4459c98de0d6
-- title:
--   Weight Compatibility Standard Kernel Data True Columns Statement
-- statement:
--   Definitions and structural lemmas for Weight Compatibility Standard Kernel Data True Columns Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightCompatibilityStandardKernelDataTrueColumnsStatement.lean

import Mathlib
import Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightCompatibilityStandardKernelDataTrueColumns
import Definitions.hex_8c.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerSizes
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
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


