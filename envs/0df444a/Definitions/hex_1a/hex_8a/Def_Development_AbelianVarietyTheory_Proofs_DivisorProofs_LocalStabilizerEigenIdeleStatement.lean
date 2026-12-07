-- Prove2me | Definitions.hex_1a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerEigenIdeleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerEigenIdeleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:32:05.058277+00:00
-- url     : https://prove2.me/theorems/1a8a7452-257b-5e17-8fb4-04f286df07ee
-- title:
--   Local Stabilizer Eigen Idele Statement
-- statement:
--   Definitions and structural lemmas for Local Stabilizer Eigen Idele Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerEigenIdeleStatement.lean

import Mathlib
import Definitions.hex_bb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerEigenIdele
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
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


