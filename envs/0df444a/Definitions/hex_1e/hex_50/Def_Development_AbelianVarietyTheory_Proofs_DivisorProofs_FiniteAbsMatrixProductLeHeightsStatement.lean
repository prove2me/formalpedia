-- Prove2me | Definitions.hex_1e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAbsMatrixProductLeHeightsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAbsMatrixProductLeHeightsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:10:48.099924+00:00
-- url     : https://prove2.me/theorems/1e50b8ac-d730-56b1-ac0b-82cab7b1cd00
-- title:
--   Finite Abs Matrix Product Le Heights Statement
-- statement:
--   Definitions and structural lemmas for Finite Abs Matrix Product Le Heights Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAbsMatrixProductLeHeightsStatement.lean

import Mathlib
import Definitions.hex_ba.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAbsMatrixProductLeHeights
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_08.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulIntSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDenom
open scoped TensorProduct NNReal Matrix


