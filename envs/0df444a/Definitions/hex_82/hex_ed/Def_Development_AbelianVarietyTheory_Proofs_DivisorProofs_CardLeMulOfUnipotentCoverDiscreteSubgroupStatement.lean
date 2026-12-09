-- Prove2me | Definitions.hex_82.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeMulOfUnipotentCoverDiscreteSubgroupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeMulOfUnipotentCoverDiscreteSubgroupStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T19:01:02.579875+00:00
-- url     : https://prove2.me/theorems/82ed125e-3c02-5c22-890c-6d1d4a943f74
-- title:
--   Card Le Mul Of Unipotent Cover Discrete Subgroup Statement
-- statement:
--   Definitions and structural lemmas for Card Le Mul Of Unipotent Cover Discrete Subgroup Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardLeMulOfUnipotentCoverDiscreteSubgroupStatement.lean

import Mathlib
import Definitions.hex_52.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeMulOfUnipotentCoverDiscreteSubgroup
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


