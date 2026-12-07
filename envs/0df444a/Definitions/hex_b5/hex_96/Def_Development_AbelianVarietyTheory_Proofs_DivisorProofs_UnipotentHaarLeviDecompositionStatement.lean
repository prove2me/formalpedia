-- Prove2me | Definitions.hex_b5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarLeviDecompositionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarLeviDecompositionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:06:30.357134+00:00
-- url     : https://prove2.me/theorems/b5964080-e0a2-5a45-8626-5ca22119765d
-- title:
--   Unipotent Haar Levi Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Haar Levi Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentHaarLeviDecompositionStatement.lean

import Mathlib
import Definitions.hex_59.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarLeviDecomposition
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


