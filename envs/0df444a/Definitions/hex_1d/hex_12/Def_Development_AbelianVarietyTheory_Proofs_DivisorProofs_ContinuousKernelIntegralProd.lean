-- Prove2me | Definitions.hex_1d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousKernelIntegralProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousKernelIntegralProd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:33:48.506003+00:00
-- url     : https://prove2.me/theorems/1d128e43-a030-5a7e-b453-98a7ab8e600f
-- title:
--   Continuous Kernel Integral Prod
-- statement:
--   Definitions and structural lemmas for Continuous Kernel Integral Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousKernelIntegralProd.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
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
open Classical
namespace GlobalTheory
end GlobalTheory


