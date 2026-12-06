-- Prove2me | Definitions.hex_f8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateLeviConjugationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateLeviConjugationStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T23:03:03.610093+00:00
-- url     : https://prove2.me/theorems/f8a07121-e296-5e6d-9d15-d760e074e749
-- title:
--   Unipotent Coordinate Levi Conjugation Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Coordinate Levi Conjugation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinateLeviConjugationStatement.lean

import Mathlib
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateLeviConjugation
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


