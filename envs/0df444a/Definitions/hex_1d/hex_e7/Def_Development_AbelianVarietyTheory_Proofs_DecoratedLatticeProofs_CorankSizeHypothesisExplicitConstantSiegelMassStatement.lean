-- Prove2me | Definitions.hex_1d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CorankSizeHypothesisExplicitConstantSiegelMassStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CorankSizeHypothesisExplicitConstantSiegelMassStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:02:24.497707+00:00
-- url     : https://prove2.me/theorems/1de74aa2-f6b0-5123-8a15-03c3da0ca916
-- title:
--   Corank Size Hypothesis Explicit Constant Siegel Mass Statement
-- statement:
--   Definitions and structural lemmas for Corank Size Hypothesis Explicit Constant Siegel Mass Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CorankSizeHypothesisExplicitConstantSiegelMassStatement.lean

import Mathlib
import Definitions.hex_b9.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CorankSizeHypothesisExplicitConstantSiegelMass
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


