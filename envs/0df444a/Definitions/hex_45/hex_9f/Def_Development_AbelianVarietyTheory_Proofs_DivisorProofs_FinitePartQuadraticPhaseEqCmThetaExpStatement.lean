-- Prove2me | Definitions.hex_45.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartQuadraticPhaseEqCmThetaExpStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartQuadraticPhaseEqCmThetaExpStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:35:11.43691+00:00
-- url     : https://prove2.me/theorems/459f801a-ae9f-5a19-8476-05f2e44e4533
-- title:
--   Finite Part Quadratic Phase Eq Cm Theta Exp Statement
-- statement:
--   Definitions and structural lemmas for Finite Part Quadratic Phase Eq Cm Theta Exp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePartQuadraticPhaseEqCmThetaExpStatement.lean

import Mathlib
import Definitions.hex_60.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartQuadraticPhaseEqCmThetaExp
import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_bd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLsB
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeilRepEqLatticeIntertwinerMulCharacter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.BotClassDict (finQ)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


