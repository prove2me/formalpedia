-- Prove2me | Definitions.hex_56.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairThetaIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairThetaIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:51:02.720922+00:00
-- url     : https://prove2.me/theorems/56cb234e-8341-5966-bd0a-7095e731a90c
-- title:
--   Adapted Plane Pair Theta Integral
-- statement:
--   Definitions and structural lemmas for Adapted Plane Pair Theta Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairThetaIntegral.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_47.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPairOfPairStatement
import Definitions.hex_73.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPairConverseStatement
import Definitions.hex_3b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneLocalStatement
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
import Definitions.hex_21.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVectorStatement
import Definitions.hex_f5.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreservesStatement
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
namespace GlobalTheory.MixXUnip
end GlobalTheory.MixXUnip


