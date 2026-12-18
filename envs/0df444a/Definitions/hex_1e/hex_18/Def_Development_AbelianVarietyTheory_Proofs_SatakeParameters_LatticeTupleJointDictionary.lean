-- Prove2me | Definitions.hex_1e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleJointDictionary
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleJointDictionary
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:43:32.525417+00:00
-- url     : https://prove2.me/theorems/1e18ab0f-1c91-57bf-9f07-63d9a3717789
-- title:
--   Lattice Tuple Joint Dictionary
-- statement:
--   Definitions and structural lemmas for Lattice Tuple Joint Dictionary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleJointDictionary.lean

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_da.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleAdelicPointStepZeroStatement
import Definitions.hex_82.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleAdelicPointStepSuccStatement
import Definitions.hex_7b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroPointMemDoubleCosetClassRepStatement
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SuccStepPointMemDoubleCosetClassRepStatement
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroKernelLatticeEqPointKernelLatticeStatement
import Definitions.hex_84.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SuccStepKernelLatticeEqPointKernelLatticeStatement
import Definitions.hex_13.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleDetEqAdelicPointDetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar


