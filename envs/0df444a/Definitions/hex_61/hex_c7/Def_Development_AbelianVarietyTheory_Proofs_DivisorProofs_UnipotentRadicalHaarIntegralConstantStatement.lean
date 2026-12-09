-- Prove2me | Definitions.hex_61.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHaarIntegralConstantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHaarIntegralConstantStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T00:14:55.136762+00:00
-- url     : https://prove2.me/theorems/61c7bb6b-9ab7-5e9f-880c-9a6d3a2b72bc
-- title:
--   Unipotent Radical Haar Integral Constant Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Radical Haar Integral Constant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalHaarIntegralConstantStatement.lean

import Mathlib
import Definitions.hex_be.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHaarIntegralConstant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)


