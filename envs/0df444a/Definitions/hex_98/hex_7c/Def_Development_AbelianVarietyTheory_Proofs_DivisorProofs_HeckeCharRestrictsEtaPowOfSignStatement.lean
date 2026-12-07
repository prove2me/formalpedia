-- Prove2me | Definitions.hex_98.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharRestrictsEtaPowOfSignStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharRestrictsEtaPowOfSignStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:56.880479+00:00
-- url     : https://prove2.me/theorems/987c50ed-d58d-5464-8149-3d7743eec9b7
-- title:
--   Hecke Char Restricts Eta Pow Of Sign Statement
-- statement:
--   Definitions and structural lemmas for Hecke Char Restricts Eta Pow Of Sign Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharRestrictsEtaPowOfSignStatement.lean

import Mathlib
import Definitions.hex_2a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharRestrictsEtaPowOfSign
import Mathlib
import Definitions.hex_c6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPhaseAt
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
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormExact
attribute [local instance] Formalism.BasicNotions.Host.cmStar


