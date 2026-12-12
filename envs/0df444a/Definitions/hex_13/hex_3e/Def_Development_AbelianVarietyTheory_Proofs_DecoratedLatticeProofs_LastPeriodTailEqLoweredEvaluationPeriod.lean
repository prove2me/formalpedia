-- Prove2me | Definitions.hex_13.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastPeriodTailEqLoweredEvaluationPeriod
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastPeriodTailEqLoweredEvaluationPeriod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:01:35.286824+00:00
-- url     : https://prove2.me/theorems/133e9b2c-213c-5adf-9b44-d540e4f13916
-- title:
--   Last Period Tail Eq Lowered Evaluation Period
-- statement:
--   Definitions and structural lemmas for Last Period Tail Eq Lowered Evaluation Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastPeriodTailEqLoweredEvaluationPeriod.lean

import Mathlib
import Definitions.hex_b2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrcSingleApply
import Definitions.hex_3c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RdEmbEvz
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsBranchingMapEquivariantNonzeroCommon
import Definitions.hex_6d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LamTEqLamTHcW
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotUnitRatioBase
import Definitions.hex_6b.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartIndexInjectiveOffLastStep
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdForm
end GlobalTheory.AdForm


