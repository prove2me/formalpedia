-- Prove2me | Definitions.hex_ce.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelContinuousFunctional
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelContinuousFunctional
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T21:19:21.294624+00:00
-- url     : https://prove2.me/theorems/ce3c578d-f814-506c-b760-877b7a6f84b8
-- title:
--   Theta Kernel Continuous Functional
-- statement:
--   Definitions and structural lemmas for Theta Kernel Continuous Functional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelContinuousFunctional.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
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
open scoped Classical
noncomputable section
namespace GlobalTheory.ThetaKernelCont
end GlobalTheory.ThetaKernelCont


