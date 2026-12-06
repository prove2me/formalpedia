-- Prove2me | Definitions.hex_8b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLeviClosureMemStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLeviClosureMemStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:01:23.868016+00:00
-- url     : https://prove2.me/theorems/8b7d1a83-6358-59ef-81be-2ade031f3974
-- title:
--   Rational Levi Closure Mem Statement
-- statement:
--   Definitions and structural lemmas for Rational Levi Closure Mem Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLeviClosureMemStatement.lean

import Mathlib
import Definitions.hex_e9.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLeviClosureMem
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


