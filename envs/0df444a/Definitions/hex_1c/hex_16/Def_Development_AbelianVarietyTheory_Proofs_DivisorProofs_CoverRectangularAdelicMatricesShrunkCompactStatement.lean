-- Prove2me | Definitions.hex_1c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRectangularAdelicMatricesShrunkCompactStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRectangularAdelicMatricesShrunkCompactStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T06:01:03.398951+00:00
-- url     : https://prove2.me/theorems/1c16fdc5-992f-559d-9fb8-e40ce0761760
-- title:
--   Cover Rectangular Adelic Matrices Shrunk Compact Statement
-- statement:
--   Definitions and structural lemmas for Cover Rectangular Adelic Matrices Shrunk Compact Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverRectangularAdelicMatricesShrunkCompactStatement.lean

import Mathlib
import Definitions.hex_60.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRectangularAdelicMatricesShrunkCompact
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


