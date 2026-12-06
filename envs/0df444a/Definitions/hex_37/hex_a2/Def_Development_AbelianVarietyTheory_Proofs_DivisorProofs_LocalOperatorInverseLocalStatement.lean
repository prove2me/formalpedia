-- Prove2me | Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorInverseLocalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorInverseLocalStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:26:10.165804+00:00
-- url     : https://prove2.me/theorems/37a26302-347a-5f02-9f76-d8dc1272fa30
-- title:
--   Local Operator Inverse Local Statement
-- statement:
--   Definitions and structural lemmas for Local Operator Inverse Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorInverseLocalStatement.lean

import Mathlib
import Definitions.hex_ae.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorInverseLocal
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval


