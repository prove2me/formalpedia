-- Prove2me | Definitions.hex_a9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFixatorEqUnipotentRadicalMulCommonFixatorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFixatorEqUnipotentRadicalMulCommonFixatorStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T17:56:02.276293+00:00
-- url     : https://prove2.me/theorems/a9cf9819-1f54-5172-81ce-fc7e34ebe11d
-- title:
--   Adelic Fixator Eq Unipotent Radical Mul Common Fixator Statement
-- statement:
--   Definitions and structural lemmas for Adelic Fixator Eq Unipotent Radical Mul Common Fixator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFixatorEqUnipotentRadicalMulCommonFixatorStatement.lean

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFixatorEqUnipotentRadicalMulCommonFixator
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)


