-- Prove2me | Definitions.hex_41.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactOfUnipotentCoordinatesMemStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactOfUnipotentCoordinatesMemStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T05:48:26.677053+00:00
-- url     : https://prove2.me/theorems/41201eec-6cab-54c6-acae-cb709ac55801
-- title:
--   Exists Is Compact Of Unipotent Coordinates Mem Statement
-- statement:
--   Definitions and structural lemmas for Exists Is Compact Of Unipotent Coordinates Mem Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsCompactOfUnipotentCoordinatesMemStatement.lean

import Mathlib
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactOfUnipotentCoordinatesMem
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


