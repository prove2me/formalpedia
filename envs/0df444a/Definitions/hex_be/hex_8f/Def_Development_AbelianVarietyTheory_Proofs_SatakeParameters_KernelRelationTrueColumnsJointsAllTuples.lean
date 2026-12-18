-- Prove2me | Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelRelationTrueColumnsJointsAllTuples
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelRelationTrueColumnsJointsAllTuples
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:45:28.598972+00:00
-- url     : https://prove2.me/theorems/be8f0a41-38c7-535a-a08a-50aa51436874
-- title:
--   Kernel Relation True Columns Joints All Tuples
-- statement:
--   Definitions and structural lemmas for Kernel Relation True Columns Joints All Tuples, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelRelationTrueColumnsJointsAllTuples.lean

import Mathlib
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnJointsHoldAllTuplesStatement
import Definitions.hex_38.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StdKerStdRdMark
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.TwV
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


