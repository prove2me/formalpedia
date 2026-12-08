-- Prove2me | Definitions.hex_0a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRationalPointsOfUnipotentCoordsRationalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRationalPointsOfUnipotentCoordsRationalStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T06:56:01.335283+00:00
-- url     : https://prove2.me/theorems/0ad784a2-d1f4-5f72-a4c6-bcdb3a7c0fa2
-- title:
--   Mem Rational Points Of Unipotent Coords Rational Statement
-- statement:
--   Definitions and structural lemmas for Mem Rational Points Of Unipotent Coords Rational Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRationalPointsOfUnipotentCoordsRationalStatement.lean

import Mathlib
import Definitions.hex_8e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRationalPointsOfUnipotentCoordsRational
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


