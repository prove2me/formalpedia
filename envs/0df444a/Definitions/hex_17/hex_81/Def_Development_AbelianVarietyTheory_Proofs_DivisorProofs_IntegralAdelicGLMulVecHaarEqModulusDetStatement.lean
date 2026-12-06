-- Prove2me | Definitions.hex_17.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicGLMulVecHaarEqModulusDetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicGLMulVecHaarEqModulusDetStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:46:50.331711+00:00
-- url     : https://prove2.me/theorems/1781e355-abad-5cd5-a093-d3bcfd1808d5
-- title:
--   Integral Adelic GLMul Vec Haar Eq Modulus Det Statement
-- statement:
--   Definitions and structural lemmas for Integral Adelic GLMul Vec Haar Eq Modulus Det Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdelicGLMulVecHaarEqModulusDetStatement.lean

import Mathlib
import Definitions.hex_3a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicGLMulVecHaarEqModulusDet
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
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


