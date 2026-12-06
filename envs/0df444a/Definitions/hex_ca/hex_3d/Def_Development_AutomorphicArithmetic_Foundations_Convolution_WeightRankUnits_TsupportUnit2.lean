-- Prove2me | Definitions.hex_ca.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_TsupportUnit2
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_TsupportUnit2
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:18:23.508482+00:00
-- url     : https://prove2.me/theorems/ca3dc36e-2356-50f1-9a8c-210dab990626
-- title:
--   Tsupport Unit2
-- statement:
--   Definitions and structural lemmas for Tsupport Unit2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/WeightRankUnits/TsupportUnit2.lean

import Definitions.hex_9a.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_DeltaProdAlt
import Definitions.hex_d0.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_NormCount
import Definitions.hex_ed.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_PolFin
import Definitions.hex_c7.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_OrbZero
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


