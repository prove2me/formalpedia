-- Prove2me | Definitions.hex_15.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralNonvanishingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralNonvanishingStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T22:05:33.51222+00:00
-- url     : https://prove2.me/theorems/157c4a5d-ce0d-5cc2-acac-b431650fd3f5
-- title:
--   Doubling Integral Nonvanishing Statement
-- statement:
--   Definitions and structural lemmas for Doubling Integral Nonvanishing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralNonvanishingStatement.lean

import Mathlib
import Definitions.hex_ba.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralNonvanishing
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


