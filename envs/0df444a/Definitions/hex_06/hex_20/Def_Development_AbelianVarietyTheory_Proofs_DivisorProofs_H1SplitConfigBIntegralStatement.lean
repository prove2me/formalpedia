-- Prove2me | Definitions.hex_06.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:39:39.326931+00:00
-- url     : https://prove2.me/theorems/06203371-b074-5ee8-8c47-2ddd8133a6cb
-- title:
--   H1 Split Config BIntegral Statement
-- statement:
--   Definitions and structural lemmas for H1 Split Config BIntegral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1SplitConfigBIntegralStatement.lean

import Mathlib
import Definitions.hex_64.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBIntegral
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)


