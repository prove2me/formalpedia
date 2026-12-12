-- Prove2me | Definitions.hex_d6.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastPeriodTailEqLoweredEvaluationPeriodStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastPeriodTailEqLoweredEvaluationPeriodStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:26:54.786651+00:00
-- url     : https://prove2.me/theorems/d609aa90-33fb-5fcd-8d3b-7bbd8718170d
-- title:
--   Last Period Tail Eq Lowered Evaluation Period Statement
-- statement:
--   Definitions and structural lemmas for Last Period Tail Eq Lowered Evaluation Period Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastPeriodTailEqLoweredEvaluationPeriodStatement.lean

import Mathlib
import Definitions.hex_13.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastPeriodTailEqLoweredEvaluationPeriod
import Mathlib
import Definitions.hex_b2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrcSingleApply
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


