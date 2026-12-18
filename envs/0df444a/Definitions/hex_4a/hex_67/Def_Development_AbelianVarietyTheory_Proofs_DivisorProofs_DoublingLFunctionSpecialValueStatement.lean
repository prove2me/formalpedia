-- Prove2me | Definitions.hex_4a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLFunctionSpecialValueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLFunctionSpecialValueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T05:29:54.667479+00:00
-- url     : https://prove2.me/theorems/4a678f9e-8d5c-503d-a9fb-b2b1b9e4f883
-- title:
--   Doubling LFunction Special Value Statement
-- statement:
--   Definitions and structural lemmas for Doubling LFunction Special Value Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingLFunctionSpecialValueStatement.lean

import Mathlib
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLFunctionSpecialValue
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)


