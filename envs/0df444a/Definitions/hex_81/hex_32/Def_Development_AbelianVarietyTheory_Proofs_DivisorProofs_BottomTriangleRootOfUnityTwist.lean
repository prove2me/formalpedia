-- Prove2me | Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleRootOfUnityTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleRootOfUnityTwist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:25:49.328725+00:00
-- url     : https://prove2.me/theorems/81325c47-7221-5ac7-8625-cfe86f3144e3
-- title:
--   Bottom Triangle Root Of Unity Twist
-- statement:
--   Definitions and structural lemmas for Bottom Triangle Root Of Unity Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleRootOfUnityTwist.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomFramesChangeStageZero
import Definitions.hex_a0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaPairSecondIsSchwartzBruhatConjHalf
import Definitions.hex_92.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaPairFirstFrameChangeUnitTranslate
import Definitions.hex_b5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaPairSecondFrameChangeUnitTranslate
import Definitions.hex_0b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryStabilizerTransitionSelfDualFrames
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.BottomFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.BottomRebase
end GlobalTheory.BottomRebase
end


