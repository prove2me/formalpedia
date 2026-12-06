-- Prove2me | Definitions.hex_42.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnipotentScalarTranslationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnipotentScalarTranslationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:05:40.518134+00:00
-- url     : https://prove2.me/theorems/421cd4a6-f1b5-5373-a551-631e5b062a03
-- title:
--   Doubled Unipotent Scalar Translation Statement
-- statement:
--   Definitions and structural lemmas for Doubled Unipotent Scalar Translation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnipotentScalarTranslationStatement.lean

import Mathlib
import Definitions.hex_50.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnipotentScalarTranslation
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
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


