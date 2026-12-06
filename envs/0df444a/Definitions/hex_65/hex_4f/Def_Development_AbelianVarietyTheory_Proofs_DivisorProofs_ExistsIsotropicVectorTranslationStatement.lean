-- Prove2me | Definitions.hex_65.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorTranslationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorTranslationStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T23:05:56.80283+00:00
-- url     : https://prove2.me/theorems/654fc9e0-1ac2-513b-b790-b05e82955a93
-- title:
--   Exists Isotropic Vector Translation Statement
-- statement:
--   Definitions and structural lemmas for Exists Isotropic Vector Translation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicVectorTranslationStatement.lean

import Mathlib
import Definitions.hex_0c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorTranslation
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


