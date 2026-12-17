-- Prove2me | Definitions.hex_4d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmoothStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmoothStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:29.213792+00:00
-- url     : https://prove2.me/theorems/4d158b3a-85af-5fca-b798-5fb421752883
-- title:
--   Hol Atlas Is Form Del Dbar Smooth Statement
-- statement:
--   Definitions and structural lemmas for Hol Atlas Is Form Del Dbar Smooth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIsFormDelDbarSmoothStatement.lean

import Mathlib
import Definitions.hex_93.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmooth
import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocalStatement
import Definitions.hex_9e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnCoefficientsDelOperatorDbarOperatorStatement
import Definitions.hex_d0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarChainRuleHolomorphicPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology


