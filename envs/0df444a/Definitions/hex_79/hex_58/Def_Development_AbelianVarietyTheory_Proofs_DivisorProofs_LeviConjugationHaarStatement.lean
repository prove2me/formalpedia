-- Prove2me | Definitions.hex_79.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConjugationHaarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConjugationHaarStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:06:48.9285+00:00
-- url     : https://prove2.me/theorems/79580841-3c2f-5904-be71-6f345d6b8ca1
-- title:
--   Levi Conjugation Haar Statement
-- statement:
--   Definitions and structural lemmas for Levi Conjugation Haar Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConjugationHaarStatement.lean

import Mathlib
import Definitions.hex_d6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConjugationHaar
import Mathlib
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
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


