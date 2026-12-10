-- Prove2me | Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStepThetaLift
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStepThetaLift
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T13:26:51.731283+00:00
-- url     : https://prove2.me/theorems/519b546b-8dfc-5cec-8843-82c504d03065
-- title:
--   Base Chain Step Theta Lift
-- statement:
--   Definitions and structural lemmas for Base Chain Step Theta Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BaseChainStepThetaLift.lean

import Mathlib
import Definitions.hex_f1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StageY
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Definitions.hex_bf.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainProjectionLevelCharacterStatement
import Definitions.hex_23.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLevelElementsStepVectorStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


