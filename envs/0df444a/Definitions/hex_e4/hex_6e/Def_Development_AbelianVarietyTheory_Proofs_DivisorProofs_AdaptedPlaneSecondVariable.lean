-- Prove2me | Definitions.hex_e4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:21:57.808386+00:00
-- url     : https://prove2.me/theorems/e46e4d41-327c-5aac-a7e9-b0b7b5c3de6c
-- title:
--   Adapted Plane Second Variable
-- statement:
--   Definitions and structural lemmas for Adapted Plane Second Variable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSecondVariable.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneRestrictionStatement
import Definitions.hex_16.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneThetaIntegralStatement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneLocalFactorStatement
import Definitions.hex_ad.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneSeesawIdentityStatement
import Definitions.hex_7a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPairStatement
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
noncomputable section
namespace GlobalTheory.MixW
end GlobalTheory.MixW


