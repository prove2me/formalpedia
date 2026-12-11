-- Prove2me | Definitions.hex_f1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueChainStabilisersEqStandardReaderPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueChainStabilisersEqStandardReaderPointsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T06:33:12.703125+00:00
-- url     : https://prove2.me/theorems/f14b0411-0373-5857-b818-a10b46f593c5
-- title:
--   True Chain Stabilisers Eq Standard Reader Points Statement
-- statement:
--   Definitions and structural lemmas for True Chain Stabilisers Eq Standard Reader Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueChainStabilisersEqStandardReaderPointsStatement.lean

import Mathlib
import Definitions.hex_4e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueChainStabilisersEqStandardBaseLevelPoints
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


