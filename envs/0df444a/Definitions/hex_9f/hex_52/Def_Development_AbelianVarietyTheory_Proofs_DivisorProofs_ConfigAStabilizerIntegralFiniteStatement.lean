-- Prove2me | Definitions.hex_9f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralFiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralFiniteStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:50:31.245503+00:00
-- url     : https://prove2.me/theorems/9f525e33-bb3e-50b5-b592-6b3bd64ca199
-- title:
--   Config AStabilizer Integral Finite Statement
-- statement:
--   Definitions and structural lemmas for Config AStabilizer Integral Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerIntegralFiniteStatement.lean

import Mathlib
import Definitions.hex_3d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerIntegralFinite
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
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


