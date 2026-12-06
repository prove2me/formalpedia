-- Prove2me | Definitions.hex_4f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NondegenerateCollisionRowBoundAtParametersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NondegenerateCollisionRowBoundAtParametersStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T18:59:16.712185+00:00
-- url     : https://prove2.me/theorems/4f2db4cd-1d05-5ba1-b586-688a8323c34b
-- title:
--   Nondegenerate Collision Row Bound At Parameters Statement
-- statement:
--   Definitions and structural lemmas for Nondegenerate Collision Row Bound At Parameters Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NondegenerateCollisionRowBoundAtParametersStatement.lean

import Mathlib
import Definitions.hex_1b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NondegenerateCollisionRowBoundAtParameters
import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
import Definitions.hex_94.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopEvaluationThresholdZero
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf GlobalTheory.Core.Deg
attribute [local instance] Formalism.BasicNotions.Host.cmStar


